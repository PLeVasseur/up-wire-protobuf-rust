-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Protobuf

/-!
# Executable Lean 4 DRT Oracle (`up-wire-protobuf-drt`)

Standalone `lake exe` target strictly outside `UpWireProtobufCoreAllProofs` and `defaultTargets`
(zero `IO` in proof modules). Reads deterministic test vectors on stdin and emits one verdict line
per vector computed directly from live `UPProtocol.Spec.Wires.Protobuf` (`up-spec-lean4` `v0.12.1`:
`varint`, `readVar`, `readU64`, `readBlock`, `keyValid`, `skipFieldValue`, `skipGroups`, `uuid`,
`uuid?`, `status`, `writeStatus?`, `status?`, `anyValid`, `uri`, `uri?`, `limit`,
`knownUriNumeric`, `uattributes`, `writeAttributes?`, `uattributes?`, `umessage`, `writeMessage?`,
`umessage?`, and `encodingId`).
-/

open UPProtocol UPProtocol.Basics UPProtocol.Wires.Protobuf

namespace UpWireProtobufDrt

private def maxGroupDepth : Nat := 64
private def maxAuthorityLen : Nat := 128
private def statusMsgCap : Nat := 16
private def attrTokenCap : Nat := 16
private def attrTraceCap : Nat := 64
private def msgPayloadCap : Nat := 32

private def bStr (b : Bool) : String := if b then "1" else "0"

private def parseToken (tokens : Array String) (idx : Nat) : Except String String :=
  match tokens[idx]? with
  | some s => .ok s
  | none => .error s!"unexpected end of tokens at index {idx}"

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseInt (tok : String) : Except String Int :=
  match tok.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some n => .ok (-(n : Int))
    | none => .error s!"invalid int: {tok}"
  | _ =>
    match tok.toNat? with
    | some n => .ok (n : Int)
    | none => .error s!"invalid int: {tok}"

private def parseI32 (tok : String) : Except String Int32 := do
  let n ← parseInt tok
  if -2147483648 ≤ n && n ≤ 2147483647 then
    .ok (Int32.ofInt n)
  else
    .error s!"int32 out of range: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def parseDescriptor (tok : String) : Except String Descriptor :=
  match tok with
  | "0" => .ok .current
  | "1" => .ok .packedAdapter
  | _ => .error s!"invalid descriptor: {tok}"

private def parseFin (bound : Nat) (tok : String) : Except String (Fin bound) := do
  let n ← parseNat tok
  if h : n < bound then .ok ⟨n, h⟩
  else .error s!"value {n} out of range for Fin {bound}"

private def hexVal (c : Char) : Except String Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else if 65 ≤ n && n ≤ 70 then .ok (n - 55)
  else .error s!"invalid hex char: {c}"

private def parseHexLoop : List Char → Bytes → Except String Bytes
  | [], acc => .ok acc.reverse
  | [_], _ => .error "odd-length hex string"
  | c1 :: c2 :: rest, acc => do
    let hi ← hexVal c1
    let lo ← hexVal c2
    parseHexLoop rest (UInt8.ofNat (hi * 16 + lo) :: acc)

private def parseHexBytes (tok : String) : Except String Bytes :=
  if tok == "-" then .ok []
  else parseHexLoop tok.toList []

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def fmtHexBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def fmtOptBytes : Option Bytes → String
  | none => "none"
  | some bs => s!"some:{fmtHexBytes bs}"

private def fmtOptString : Option String → String
  | none => "none"
  | some s => s!"some:{fmtHexBytes s.toUTF8.toList}"

private def fmtBytesCsv (bss : List Bytes) : String :=
  if bss.isEmpty then "-"
  else String.intercalate "," (bss.map fmtHexBytes)

private def fmtOptUuid : Option UUID → String
  | none => "none"
  | some id => s!"{id.msb.val},{id.lsb.val}"

private def fmtUUri (u : UUri) : String :=
  s!"{fmtHexBytes u.authorityName.toUTF8.toList},{u.typeId.val},{u.instanceId.val},{u.major.val},{u.resourceId.val}"

private def fmtOptUUri : Option UUri → String
  | none => "none"
  | some u => fmtUUri u

private def fmtOptU32 : Option (Fin (2 ^ 32)) → String
  | none => "none"
  | some v => toString v.val

private def fmtOptI32 : Option Int32 → String
  | none => "none"
  | some v => toString v.toInt

private def fmtOptU16 : Option Id16 → String
  | none => "none"
  | some v => toString v.val

private def fmtDecodedAttributes (a : DecodedAttributes) : String :=
  String.intercalate "|" [
    fmtOptUuid a.id,
    toString a.kind.toInt,
    fmtOptUUri a.source,
    fmtOptUUri a.sink,
    toString a.priority.toInt,
    toString a.ttl.val,
    fmtOptU32 a.permissionLevel,
    fmtOptI32 a.commstatus,
    fmtOptUuid a.requestId,
    fmtOptString a.token,
    fmtOptString a.traceparent,
    fmtOptU16 a.encoding
  ]

/-! ## GD-1 & Fine-Grained Error Classification Anchored to Live `UPProtocol.Wires.Protobuf` -/

private inductive DecodeFail where
  | malformed
  | outOfRange
  | depthExceeded
  | invalidUuid
  | authorityTooLong
  deriving DecidableEq

private def decodeFailName : DecodeFail → String
  | .malformed => "malformed"
  | .outOfRange => "out_of_range"
  | .depthExceeded => "depth_exceeded"
  | .invalidUuid => "invalid_uuid"
  | .authorityTooLong => "authority_too_long"

private def decodeFailStatus : DecodeFail → Nat
  | .malformed | .invalidUuid | .authorityTooLong => UCode.invalidArgument.toNat
  | .outOfRange => UCode.outOfRange.toNat
  | .depthExceeded => UCode.resourceExhausted.toNat

private def needGD {α : Type} : Option α → Except DecodeFail α
  | some a => .ok a
  | none => .error .malformed

private def checkGD (b : Bool) : Except DecodeFail Unit :=
  if b then .ok () else .error .malformed

private def skipGroupsGD : Nat → List Nat → Bytes → Except DecodeFail Bytes
  | _, [], xs => .ok xs
  | 0, _ :: _, _ => .error .malformed
  | fuel + 1, openField :: stack, bs => do
    let (key, rest) ← needGD (readVar 5 bs)
    checkGD (keyValid key)
    let f := key / 8
    let wt := key % 8
    match wt with
    | 0 => let (_, after) ← needGD (readU64 rest); skipGroupsGD fuel (openField :: stack) after
    | 1 => if 8 ≤ rest.length then skipGroupsGD fuel (openField :: stack) (rest.drop 8) else .error .malformed
    | 2 => let (_, after) ← needGD (readBlock rest); skipGroupsGD fuel (openField :: stack) after
    | 3 =>
      if (openField :: stack).length < maxGroupDepth then
        skipGroupsGD fuel (f :: openField :: stack) rest
      else
        .error .depthExceeded
    | 4 => if f = openField then skipGroupsGD fuel stack rest else .error .malformed
    | 5 => if 4 ≤ rest.length then skipGroupsGD fuel (openField :: stack) (rest.drop 4) else .error .malformed
    | _ => .error .malformed

private def skipFieldValueGD (field wt : Nat) (xs : Bytes) : Except DecodeFail Bytes :=
  match wt with
  | 0 => (needGD (readU64 xs)).map Prod.snd
  | 1 => if 8 ≤ xs.length then .ok (xs.drop 8) else .error .malformed
  | 2 => (needGD (readBlock xs)).map Prod.snd
  | 3 => skipGroupsGD xs.length [field] xs
  | 5 => if 4 ≤ xs.length then .ok (xs.drop 4) else .error .malformed
  | _ => .error .malformed

private def readWordsGD : Nat → UUID → Bytes → Except DecodeFail UUID
  | _, id, [] => .ok id
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, id, x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      checkGD (wt == 1)
      let (n, after) ← needGD (takeWord 8 rest)
      readWordsGD fuel { id with msb := Fin.ofNat _ n } after
    else if field = 2 then
      checkGD (wt == 1)
      let (n, after) ← needGD (takeWord 8 rest)
      readWordsGD fuel { id with lsb := Fin.ofNat _ n } after
    else
      let after ← skipFieldValueGD field wt rest
      readWordsGD fuel id after

private def uuidGD (bs : Bytes) : Except DecodeFail UUID :=
  readWordsGD bs.length ⟨0, 0⟩ bs

private def anyEnvelopeGD : Nat → Bytes → Except DecodeFail Unit
  | _, [] => .ok ()
  | 0, _ :: _ => .error .malformed
  | k + 1, x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      checkGD (wt == 2)
      let (bs, r) ← needGD (readBlock rest)
      checkGD (string? bs).isSome
      anyEnvelopeGD k r
    else if field = 2 then
      checkGD (wt == 2)
      let (_, r) ← needGD (readBlock rest)
      anyEnvelopeGD k r
    else
      let r ← skipFieldValueGD field wt rest
      anyEnvelopeGD k r

private def anyValidGD (bs : Bytes) : Except DecodeFail Unit :=
  anyEnvelopeGD bs.length bs

private def readInt32GD (wt : Nat) (rest : Bytes) : Except DecodeFail (Int32 × Bytes) := do
  checkGD (wt == 0)
  let (n, after) ← needGD (readU64 rest)
  match int32? n with
  | some c => .ok (c, after)
  | none => .error .outOfRange

private def readStatusGD : Nat → UStatus → Bytes → Except DecodeFail UStatus
  | _, s, [] => .ok s
  | 0, _, _ :: _ => .error .malformed
  | k + 1, s, x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      let (code, after) ← readInt32GD wt rest
      readStatusGD k { s with code } after
    else if field = 2 then
      checkGD (wt == 2)
      let (sbs, after) ← needGD (readBlock rest)
      let text ← needGD (string? sbs)
      readStatusGD k { s with message := some text } after
    else if field = 3 then
      checkGD (wt == 2)
      let (dbs, after) ← needGD (readBlock rest)
      anyValidGD dbs
      readStatusGD k { s with details := s.details ++ [dbs] } after
    else
      let after ← skipFieldValueGD field wt rest
      readStatusGD k s after

private def statusGD (bs : Bytes) : Except DecodeFail UStatus :=
  readStatusGD bs.length { code := 0 } bs

private def fieldsGD (d : Descriptor) : Nat → Fields → Bytes → Except DecodeFail Fields
  | _, f, [] => .ok f
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, f, x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      checkGD (wt == 2)
      let (sbs, after) ← needGD (readBlock rest)
      let host ← needGD (string? sbs)
      fieldsGD d fuel { f with host := some host } after
    else if knownUriNumeric (some d) field then
      checkGD (wt == 0)
      let (n, after) ← needGD (readVar 5 rest)
      if n ≥ 2 ^ 32 || n ≥ limit d key then
        .error .outOfRange
      else
        let next ← match field with
          | 2 => Except.ok { f with entity := some n }
          | 3 => Except.ok { f with third := some n }
          | 4 => Except.ok { f with fourth := some n }
          | 5 => Except.ok { f with fifth := some n }
          | _ => Except.error .malformed
        fieldsGD d fuel next after
    else
      let after ← skipFieldValueGD field wt rest
      fieldsGD d fuel f after

private def convertUriGD (d : Descriptor) (f : Fields) : Except DecodeFail UUri := do
  let u ← needGD (convert? d f)
  if u.authorityName.toUTF8.size > maxAuthorityLen then
    .error .authorityTooLong
  else
    .ok u

private def uriGD (d : Descriptor) (bs : Bytes) : Except DecodeFail UUri := do
  let f ← fieldsGD d bs.length {} bs
  convertUriGD d f

private def readUint32GD (wt : Nat) (rest : Bytes) : Except DecodeFail (Fin (2 ^ 32) × Bytes) := do
  checkGD (wt == 0)
  let (n, after) ← needGD (readVar 5 rest)
  if h : n < 2 ^ 32 then .ok (⟨n, h⟩, after) else .error .outOfRange

private def readEncodingGD (wt : Nat) (rest : Bytes) : Except DecodeFail (Id16 × Bytes) := do
  let (v, after) ← readUint32GD wt rest
  if h : v.val < 65536 then .ok (⟨v.val, h⟩, after) else .error .outOfRange

private def readAttributesGD (d : Descriptor) :
    Nat → WireAttributes → Bytes → Except DecodeFail WireAttributes
  | _, a, [] => .ok a
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, a, x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    match field with
    | 1 =>
      checkGD (wt == 2)
      let (ubs, after) ← needGD (readBlock rest)
      let id ← readWordsGD ubs.length (a.id.getD ⟨0, 0⟩) ubs
      readAttributesGD d fuel { a with id := some id } after
    | 2 =>
      let (kind, after) ← readInt32GD wt rest
      readAttributesGD d fuel { a with kind } after
    | 3 =>
      checkGD (wt == 2)
      let (ubs, after) ← needGD (readBlock rest)
      let f ← fieldsGD d ubs.length (a.source.getD {}) ubs
      readAttributesGD d fuel { a with source := some f } after
    | 4 =>
      checkGD (wt == 2)
      let (ubs, after) ← needGD (readBlock rest)
      let f ← fieldsGD d ubs.length (a.sink.getD {}) ubs
      readAttributesGD d fuel { a with sink := some f } after
    | 5 =>
      let (priority, after) ← readInt32GD wt rest
      readAttributesGD d fuel { a with priority } after
    | 6 =>
      let (ttl, after) ← readUint32GD wt rest
      readAttributesGD d fuel { a with ttl } after
    | 7 =>
      let (pl, after) ← readUint32GD wt rest
      readAttributesGD d fuel { a with permissionLevel := some pl } after
    | 8 =>
      let (c, after) ← readInt32GD wt rest
      readAttributesGD d fuel { a with commstatus := some c } after
    | 9 =>
      checkGD (wt == 2)
      let (ubs, after) ← needGD (readBlock rest)
      let rid ← readWordsGD ubs.length (a.requestId.getD ⟨0, 0⟩) ubs
      readAttributesGD d fuel { a with requestId := some rid } after
    | 10 =>
      checkGD (wt == 2)
      let (sbs, after) ← needGD (readBlock rest)
      let tok ← needGD (string? sbs)
      readAttributesGD d fuel { a with token := some tok } after
    | 11 =>
      checkGD (wt == 2)
      let (sbs, after) ← needGD (readBlock rest)
      let tr ← needGD (string? sbs)
      readAttributesGD d fuel { a with traceparent := some tr } after
    | 12 =>
      let (enc, after) ← readEncodingGD wt rest
      readAttributesGD d fuel { a with encoding := some enc } after
    | _ =>
      let after ← skipFieldValueGD field wt rest
      readAttributesGD d fuel a after

private def optConvertUriGD (d : Descriptor) : Option Fields → Except DecodeFail (Option UUri)
  | none => .ok none
  | some f => (convertUriGD d f).map some

private def finalizeAttributesGD (d : Descriptor) (a : WireAttributes) :
    Except DecodeFail DecodedAttributes := do
  let src ← optConvertUriGD d a.source
  let dst ← optConvertUriGD d a.sink
  return ⟨a.id, a.kind, src, dst, a.priority, a.ttl, a.permissionLevel, a.commstatus,
    a.requestId, a.token, a.traceparent, a.encoding⟩

private def uattributesGD (d : Descriptor) (bs : Bytes) : Except DecodeFail DecodedAttributes := do
  let a ← readAttributesGD d bs.length {} bs
  finalizeAttributesGD d a

private def readMessageGD (d : Descriptor) :
    Nat → WireAttributes × Option Bytes → Bytes →
      Except DecodeFail (WireAttributes × Option Bytes)
  | _, acc, [] => .ok acc
  | 0, _, _ :: _ => .error .malformed
  | fuel + 1, (attrs, pay), x :: xs => do
    let (key, rest) ← needGD (readVar 5 (x :: xs))
    checkGD (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      checkGD (wt == 2)
      let (abs, after) ← needGD (readBlock rest)
      let attrs' ← readAttributesGD d abs.length attrs abs
      readMessageGD d fuel (attrs', pay) after
    else if field = 2 then
      checkGD (wt == 2)
      let (pbs, after) ← needGD (readBlock rest)
      readMessageGD d fuel (attrs, some pbs) after
    else
      let after ← skipFieldValueGD field wt rest
      readMessageGD d fuel (attrs, pay) after

private def umessageGD (d : Descriptor) (bs : Bytes) : Except DecodeFail WireMessage := do
  let (attrs, pay) ← readMessageGD d bs.length ({}, none) bs
  let decoded ← finalizeAttributesGD d attrs
  return { attributes := decoded, payload := pay }

/-! ## Shared Input Parsers for `UUri` and `UAttributes` -/

private def parseUUriTokens (tokens : Array String) (start : Nat) : Except String (UUri × Nat) := do
  let authBytes ← parseHexBytes (← parseToken tokens start)
  let some authStr := string? authBytes
    | throw s!"invalid UTF-8 in input UUri authority at index {start}"
  if authBytes.length > maxAuthorityLen then
    throw s!"input UUri authority exceeds {maxAuthorityLen} bytes at index {start}"
  let typeId ← parseFin 65536 (← parseToken tokens (start + 1))
  let instId ← parseFin 65536 (← parseToken tokens (start + 2))
  let major ← parseFin 256 (← parseToken tokens (start + 3))
  let resId ← parseFin 65536 (← parseToken tokens (start + 4))
  return (⟨authStr, typeId, instId, major, resId⟩, start + 5)

private structure RawAttrInput where
  id : Option UUID
  kind : Int32
  source : Option UUri
  sink : Option UUri
  priority : Int32
  ttl : Fin (2 ^ 32)
  permissionLevel : Option (Fin (2 ^ 32))
  commstatus : Option Int32
  requestId : Option UUID
  tokenBytes : Option Bytes
  traceBytes : Option Bytes
  encoding : Option Id16

private def parseAttrInput (tokens : Array String) (start : Nat) :
    Except String (RawAttrInput × Nat) := do
  let mut idx := start
  let hasId ← parseBool (← parseToken tokens idx); idx := idx + 1
  let id : Option UUID ←
    if hasId then
      let m ← parseFin (2 ^ 64) (← parseToken tokens idx); idx := idx + 1
      let l ← parseFin (2 ^ 64) (← parseToken tokens idx); idx := idx + 1
      pure (some ⟨m, l⟩)
    else pure none

  let kind ← parseI32 (← parseToken tokens idx); idx := idx + 1

  let hasSrc ← parseBool (← parseToken tokens idx); idx := idx + 1
  let source : Option UUri ←
    if hasSrc then
      let (u, next) ← parseUUriTokens tokens idx
      idx := next
      pure (some u)
    else pure none

  let hasSink ← parseBool (← parseToken tokens idx); idx := idx + 1
  let sink : Option UUri ←
    if hasSink then
      let (u, next) ← parseUUriTokens tokens idx
      idx := next
      pure (some u)
    else pure none

  let priority ← parseI32 (← parseToken tokens idx); idx := idx + 1
  let ttl ← parseFin (2 ^ 32) (← parseToken tokens idx); idx := idx + 1

  let hasPl ← parseBool (← parseToken tokens idx); idx := idx + 1
  let permissionLevel : Option (Fin (2 ^ 32)) ←
    if hasPl then
      let v ← parseFin (2 ^ 32) (← parseToken tokens idx); idx := idx + 1
      pure (some v)
    else pure none

  let hasCs ← parseBool (← parseToken tokens idx); idx := idx + 1
  let commstatus : Option Int32 ←
    if hasCs then
      let v ← parseI32 (← parseToken tokens idx); idx := idx + 1
      pure (some v)
    else pure none

  let hasReq ← parseBool (← parseToken tokens idx); idx := idx + 1
  let requestId : Option UUID ←
    if hasReq then
      let m ← parseFin (2 ^ 64) (← parseToken tokens idx); idx := idx + 1
      let l ← parseFin (2 ^ 64) (← parseToken tokens idx); idx := idx + 1
      pure (some ⟨m, l⟩)
    else pure none

  let hasTok ← parseBool (← parseToken tokens idx); idx := idx + 1
  let tokenBytes : Option Bytes ←
    if hasTok then
      let bs ← parseHexBytes (← parseToken tokens idx); idx := idx + 1
      pure (some bs)
    else pure none

  let hasTrace ← parseBool (← parseToken tokens idx); idx := idx + 1
  let traceBytes : Option Bytes ←
    if hasTrace then
      let bs ← parseHexBytes (← parseToken tokens idx); idx := idx + 1
      pure (some bs)
    else pure none

  let hasEnc ← parseBool (← parseToken tokens idx); idx := idx + 1
  let encoding : Option Id16 ←
    if hasEnc then
      let v ← parseFin 65536 (← parseToken tokens idx); idx := idx + 1
      pure (some v)
    else pure none

  return ({
    id, kind, source, sink, priority, ttl, permissionLevel, commstatus,
    requestId, tokenBytes, traceBytes, encoding
  }, idx)

private def rawAttrToDecoded? (inp : RawAttrInput) : Option DecodedAttributes := do
  let tok ← match inp.tokenBytes with
    | none => some none
    | some bs => (string? bs).map some
  let tr ← match inp.traceBytes with
    | none => some none
    | some bs => (string? bs).map some
  return ⟨inp.id, inp.kind, inp.source, inp.sink, inp.priority, inp.ttl,
    inp.permissionLevel, inp.commstatus, inp.requestId, tok, tr, inp.encoding⟩

private def attrInputExceedsCap (inp : RawAttrInput) : Bool :=
  inp.tokenBytes.any (fun (bs : Bytes) => decide (bs.length > attrTokenCap)) ||
  inp.traceBytes.any (fun (bs : Bytes) => decide (bs.length > attrTraceCap))

private def decodedAttrExceedsCap (da : DecodedAttributes) : Bool :=
  da.token.any (fun (s : String) => decide (s.toUTF8.size > attrTokenCap)) ||
  da.traceparent.any (fun (s : String) => decide (s.toUTF8.size > attrTraceCap))

/-! ## Category 1: `varint` -/

private def evalVarint (tokens : Array String) : Except String String := do
  if tokens.size != 8 then throw s!"varint: expected 8 tokens, got {tokens.size}"
  let id := tokens[1]!
  let encVal ← parseFin (2 ^ 64) tokens[2]!
  let varBytes ← parseHexBytes tokens[3]!
  let tagBytes ← parseHexBytes tokens[4]!
  let skipFieldNum ← parseNat tokens[5]!
  let skipWt ← parseNat tokens[6]!
  let skipBytes ← parseHexBytes tokens[7]!

  let encoded := varint 10 encVal.val
  if readU64 encoded != some (encVal.val, []) then
    throw s!"varint {id}: varint/readU64 round-trip failed for {encVal.val}"
  let encStr := s!"{encoded.length}:{fmtHexBytes encoded}"

  let u64Res := readU64 varBytes
  let u64Str :=
    match u64Res with
    | none => "none"
    | some (v, rest) => s!"ok:{v}:{varBytes.length - rest.length}"

  let canonU64Str :=
    match u64Res with
    | none => "none"
    | some (v, rest) =>
      let consumed := varBytes.length - rest.length
      if consumed == (varint 10 v).length then s!"ok:{v}:{consumed}" else "none"

  let var5Res := readVar 5 varBytes
  let var5Str :=
    match var5Res with
    | none => "none"
    | some (v, rest) => s!"ok:{v}:{varBytes.length - rest.length}"

  let u32Str :=
    match var5Res with
    | none => "err:malformed"
    | some (v, rest) =>
      if v < 2 ^ 32 then s!"ok:{v}:{varBytes.length - rest.length}"
      else "err:out_of_range"

  let canonU32Str :=
    match var5Res with
    | none => "err:malformed"
    | some (v, rest) =>
      let consumed := varBytes.length - rest.length
      if consumed != (varint 10 v).length then "err:malformed"
      else if v < 2 ^ 32 then s!"ok:{v}:{consumed}"
      else "err:out_of_range"

  let blockStr :=
    match readBlock varBytes with
    | none => "none"
    | some (body, rest) =>
      let header := varBytes.length - (body.length + rest.length)
      s!"ok:{header}:{body.length}"

  let tagStr :=
    match (readVar 5 tagBytes).filter (fun p => keyValid p.1) with
    | none => "none"
    | some (k, rest) =>
      let consumed := tagBytes.length - rest.length
      s!"ok:{k / 8}:{k % 8}:{k}:{consumed}"

  let specSkip := skipFieldValue skipFieldNum skipWt skipBytes
  let gdSkip := skipFieldValueGD skipFieldNum skipWt skipBytes
  let skipStr ←
    match gdSkip with
    | .ok rest =>
      if specSkip != some rest then
        throw s!"varint {id}: skipFieldValueGD=ok diverged from live skipFieldValue"
      pure s!"ok:{skipBytes.length - rest.length}"
    | .error .malformed =>
      if specSkip.isSome then
        throw s!"varint {id}: skipFieldValueGD=malformed but live skipFieldValue=some"
      pure "err:malformed"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"varint {id}: unexpected skip error {decodeFailName e}"

  return s!"varint {id} {encStr} {u64Str} {canonU64Str} {var5Str} {u32Str} {canonU32Str} {blockStr} {tagStr} {skipStr}"

/-! ## Category 2: `uuid` -/

private def evalUuid (tokens : Array String) : Except String String := do
  if tokens.size != 6 then throw s!"uuid: expected 6 tokens, got {tokens.size}"
  let id := tokens[1]!
  let msb ← parseFin (2 ^ 64) tokens[2]!
  let lsb ← parseFin (2 ^ 64) tokens[3]!
  let outCap ← parseNat tokens[4]!
  let wire ← parseHexBytes tokens[5]!

  let u : UUID := ⟨msb, lsb⟩
  let encBytes := uuid u
  if uuid? encBytes != some u then
    throw s!"uuid {id}: uuid/uuid? round-trip failed"
  let encStr :=
    if encBytes.length ≤ outCap then s!"ok:{encBytes.length}:{fmtHexBytes encBytes}"
    else "err:output_too_small"

  let specDec := uuid? wire
  let gdDec := uuidGD wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"uuid {id}: uuidGD=ok diverged from live uuid?"
      pure s!"ok:{decoded.msb.val}:{decoded.lsb.val}:{bStr decoded.isV7}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"uuid {id}: uuidGD=malformed but live uuid?=some"
      pure "err:malformed"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"uuid {id}: unexpected uuidGD error {decodeFailName e}"

  let decV7Str :=
    match gdDec with
    | .ok decoded =>
      if decoded.isV7 then s!"ok:{decoded.msb.val}:{decoded.lsb.val}"
      else "err:invalid_uuid"
    | .error e => s!"err:{decodeFailName e}"

  let codecEncStr :=
    if !u.isV7 then s!"err:{UCode.invalidArgument.toNat}"
    else if encBytes.length > outCap then s!"err:{UCode.resourceExhausted.toNat}"
    else s!"ok:{encodingId.val}:{encBytes.length}:{fmtHexBytes encBytes}"

  let codecDecStr :=
    match gdDec with
    | .ok decoded =>
      if decoded.isV7 then s!"ok:{decoded.msb.val}:{decoded.lsb.val}"
      else s!"err:{UCode.invalidArgument.toNat}"
    | .error e => s!"err:{decodeFailStatus e}"

  return s!"uuid {id} {encStr} {decStr} {decV7Str} {codecEncStr} {codecDecStr}"

/-! ## Category 3: `status` -/

private def firstInvalidDetail (idx : Nat) : List Bytes → Option (Nat × DecodeFail)
  | [] => none
  | d :: ds =>
    match anyValidGD d with
    | .ok () => firstInvalidDetail (idx + 1) ds
    | .error e => some (idx, e)

private def evalStatus (tokens : Array String) : Except String String := do
  if tokens.size < 6 then throw s!"status: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let code ← parseI32 tokens[2]!
  let hasMsg ← parseBool tokens[3]!
  let mut idx := 4
  let msgOpt : Option String ←
    if hasMsg then
      let bs ← parseHexBytes (← parseToken tokens idx)
      idx := idx + 1
      match string? bs with
      | some s => pure (some s)
      | none => throw s!"status {id}: input message bytes must be valid UTF-8"
    else
      pure none
  let nDetails ← parseNat (← parseToken tokens idx); idx := idx + 1
  let mut details : List Bytes := []
  for _ in [:nDetails] do
    let d ← parseHexBytes (← parseToken tokens idx)
    details := details ++ [d]
    idx := idx + 1
  let outCap ← parseNat (← parseToken tokens idx); idx := idx + 1
  let wire ← parseHexBytes (← parseToken tokens idx); idx := idx + 1
  if idx != tokens.size then
    throw s!"status {id}: trailing tokens ({idx} != {tokens.size})"

  let st : UStatus := { code, message := msgOpt, details }
  let encStr ←
    match firstInvalidDetail 0 details with
    | some (badIdx, reason) =>
      if reason == .malformed && (writeStatus? st).isSome then
        throw s!"status {id}: malformed detail {badIdx} accepted by live writeStatus?"
      pure s!"err:invalid_detail:{badIdx}:{decodeFailName reason}"
    | none =>
      let some encBytes := writeStatus? st
        | throw s!"status {id}: expected live writeStatus?=some on valid details"
      if status? encBytes != some st then
        throw s!"status {id}: status/status? round-trip failed"
      if encBytes.length ≤ outCap then
        pure s!"ok:{encBytes.length}:{fmtHexBytes encBytes}"
      else
        pure "err:output_too_small"

  let specDec := status? wire
  let gdDec := statusGD wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"status {id}: statusGD=ok diverged from live status?"
      pure s!"ok:{decoded.code.toInt}:{fmtOptString decoded.message}:{decoded.details.length}:{fmtBytesCsv decoded.details}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"status {id}: statusGD=malformed but live status?=some"
      pure "err:malformed"
    | .error .outOfRange =>
      if specDec.isSome then
        throw s!"status {id}: statusGD=outOfRange but live status?=some"
      pure "err:out_of_range"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"status {id}: unexpected statusGD error {decodeFailName e}"

  let codecEncStr ←
    if msgOpt.any (fun (m : String) => decide (m.toUTF8.size > statusMsgCap)) then
      pure s!"owned_err:{UCode.resourceExhausted.toNat}"
    else
      let ownedSt : UStatus := { code, message := msgOpt, details := [] }
      let some encBytes := writeStatus? ownedSt
        | throw s!"status {id}: expected live writeStatus?=some on detail-free owned status"
      if encBytes.length > outCap then
        pure s!"err:{UCode.resourceExhausted.toNat}"
      else
        pure s!"ok:{encBytes.length}:{fmtHexBytes encBytes}"

  let codecDecStr :=
    match gdDec with
    | .error e => s!"err:{decodeFailStatus e}"
    | .ok decoded =>
      if !decoded.details.isEmpty || decoded.message.any (fun (m : String) => decide (m.toUTF8.size > statusMsgCap)) then
        s!"err:{UCode.resourceExhausted.toNat}"
      else
        s!"ok:{decoded.code.toInt}:{fmtOptString decoded.message}"

  return s!"status {id} {encStr} {decStr} {codecEncStr} {codecDecStr}"

/-! ## Category 4: `uuri_current` -/

private def evalUUriCurrent (tokens : Array String) : Except String String := do
  if tokens.size != 9 then throw s!"uuri_current: expected 9 tokens, got {tokens.size}"
  let id := tokens[1]!
  let (u, next) ← parseUUriTokens tokens 2
  let outCap ← parseNat (← parseToken tokens next)
  let wire ← parseHexBytes (← parseToken tokens (next + 1))

  let encBytes := uri u
  if uri? .current encBytes != some u then
    throw s!"uuri_current {id}: uri/uri? round-trip failed"
  let encStr :=
    if encBytes.length ≤ outCap then s!"ok:{encBytes.length}:{fmtHexBytes encBytes}"
    else "err:output_too_small"

  let specDec := uri? .current wire
  let gdDec := uriGD .current wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"uuri_current {id}: uriGD=ok diverged from live uri? .current"
      pure s!"ok:{fmtUUri decoded}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"uuri_current {id}: uriGD=malformed but live uri? .current=some"
      pure "err:malformed"
    | .error .outOfRange =>
      if specDec.isSome then
        throw s!"uuri_current {id}: uriGD=outOfRange but live uri? .current=some"
      pure "err:out_of_range"
    | .error .authorityTooLong =>
      if !specDec.any (fun decoded => decide (decoded.authorityName.toUTF8.size > maxAuthorityLen)) then
        throw s!"uuri_current {id}: uriGD=authorityTooLong inconsistent with live uri? .current"
      pure "err:authority_too_long"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"uuri_current {id}: unexpected uriGD error {decodeFailName e}"

  let codecEncStr :=
    if encBytes.length ≤ outCap then s!"ok:{encBytes.length}:{fmtHexBytes encBytes}"
    else s!"err:{UCode.resourceExhausted.toNat}"

  let codecDecStr :=
    match gdDec with
    | .ok decoded => s!"ok:{fmtUUri decoded}"
    | .error e => s!"err:{decodeFailStatus e}"

  return s!"uuri_current {id} {encStr} {decStr} {codecEncStr} {codecDecStr}"

/-! ## Category 5: `uuri_packed_adapter` -/

private def evalUUriPackedAdapter (tokens : Array String) : Except String String := do
  if tokens.size != 9 then throw s!"uuri_packed_adapter: expected 9 tokens, got {tokens.size}"
  let id := tokens[1]!
  let (_u, next) ← parseUUriTokens tokens 2
  let _outCap ← parseNat (← parseToken tokens next)
  let wire ← parseHexBytes (← parseToken tokens (next + 1))

  let specDec := uri? .packedAdapter wire
  let gdDec := uriGD .packedAdapter wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"uuri_packed_adapter {id}: uriGD=ok diverged from live uri? .packedAdapter"
      pure s!"ok:{fmtUUri decoded}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"uuri_packed_adapter {id}: uriGD=malformed but live uri? .packedAdapter=some"
      pure "err:malformed"
    | .error .outOfRange =>
      if specDec.isSome then
        throw s!"uuri_packed_adapter {id}: uriGD=outOfRange but live uri? .packedAdapter=some"
      pure "err:out_of_range"
    | .error .authorityTooLong =>
      if !specDec.any (fun decoded => decide (decoded.authorityName.toUTF8.size > maxAuthorityLen)) then
        throw s!"uuri_packed_adapter {id}: uriGD=authorityTooLong inconsistent with live uri? .packedAdapter"
      pure "err:authority_too_long"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"uuri_packed_adapter {id}: unexpected uriGD error {decodeFailName e}"

  let codecEncStr := s!"err:{UCode.unimplemented.toNat}"
  let codecDecStr :=
    match gdDec with
    | .ok decoded => s!"ok:{fmtUUri decoded}"
    | .error e => s!"err:{decodeFailStatus e}"

  return s!"uuri_packed_adapter {id} {decStr} {codecEncStr} {codecDecStr}"

/-! ## Category 6: `uattributes` -/

private def evalUAttributes (tokens : Array String) : Except String String := do
  if tokens.size < 16 then throw s!"uattributes: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let desc ← parseDescriptor tokens[2]!
  let (inp, idx) ← parseAttrInput tokens 3
  let outCap ← parseNat (← parseToken tokens idx)
  let wire ← parseHexBytes (← parseToken tokens (idx + 1))
  if idx + 2 != tokens.size then
    throw s!"uattributes {id}: trailing tokens ({idx + 2} != {tokens.size})"

  let encRes : Except String (Option Bytes) :=
    match rawAttrToDecoded? inp with
    | none => .ok none
    | some da =>
      match writeAttributes? da with
      | some bs =>
        if uattributes? .current bs != some da then
          .error s!"uattributes {id}: writeAttributes?/uattributes? round-trip failed"
        else
          .ok (some bs)
      | none => .error s!"uattributes {id}: unexpected writeAttributes?=none"
  let optEncBytes ← encRes

  let encStr :=
    match optEncBytes with
    | none => "err:invalid_utf8"
    | some bs =>
      if bs.length ≤ outCap then s!"ok:{bs.length}:{fmtHexBytes bs}"
      else "err:output_too_small"

  let specDec := uattributes? desc wire
  let gdDec := uattributesGD desc wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"uattributes {id}: uattributesGD=ok diverged from live uattributes?"
      pure s!"ok:{fmtDecodedAttributes decoded}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"uattributes {id}: uattributesGD=malformed but live uattributes?=some"
      pure "err:malformed"
    | .error .outOfRange =>
      if specDec.isSome then
        throw s!"uattributes {id}: uattributesGD=outOfRange but live uattributes?=some"
      pure "err:out_of_range"
    | .error .authorityTooLong =>
      pure "err:authority_too_long"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"uattributes {id}: unexpected uattributesGD error {decodeFailName e}"

  let codecEncStr :=
    if attrInputExceedsCap inp then
      s!"copy_err:{UCode.resourceExhausted.toNat}"
    else
      match desc with
      | .packedAdapter => s!"err:{UCode.unimplemented.toNat}"
      | .current =>
        match optEncBytes with
        | none => s!"err:{UCode.invalidArgument.toNat}"
        | some bs =>
          if bs.length ≤ outCap then s!"ok:{bs.length}:{fmtHexBytes bs}"
          else s!"err:{UCode.resourceExhausted.toNat}"

  let codecDecStr :=
    match gdDec with
    | .error e => s!"err:{decodeFailStatus e}"
    | .ok decoded =>
      if (kind? decoded.kind).isNone then
        s!"err:{UCode.invalidArgument.toNat}"
      else if decodedAttrExceedsCap decoded then
        s!"err:{UCode.resourceExhausted.toNat}"
      else
        s!"ok:{fmtDecodedAttributes decoded}"

  return s!"uattributes {id} {encStr} {decStr} {codecEncStr} {codecDecStr}"

/-! ## Category 7: `umessage` -/

private def evalUMessage (tokens : Array String) : Except String String := do
  if tokens.size < 7 then throw s!"umessage: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let desc ← parseDescriptor tokens[2]!
  let hasAttrs ← parseBool tokens[3]!
  let mut idx := 4
  let inpOpt : Option RawAttrInput ←
    if hasAttrs then
      let (inp, next) ← parseAttrInput tokens idx
      idx := next
      pure (some inp)
    else
      pure none
  let hasPayload ← parseBool (← parseToken tokens idx); idx := idx + 1
  let payOpt : Option Bytes ←
    if hasPayload then
      let p ← parseHexBytes (← parseToken tokens idx); idx := idx + 1
      pure (some p)
    else
      pure none
  let outCap ← parseNat (← parseToken tokens idx); idx := idx + 1
  let wire ← parseHexBytes (← parseToken tokens idx); idx := idx + 1
  if idx != tokens.size then
    throw s!"umessage {id}: trailing tokens ({idx} != {tokens.size})"

  let optEncBytes : Option Bytes ←
    match inpOpt with
    | none =>
      let wm : WireMessage := { attributes := {}, payload := payOpt }
      let some bs := writeMessage? wm
        | throw s!"umessage {id}: unexpected writeMessage?=none on empty attributes"
      if umessage? .current bs != some wm then
        throw s!"umessage {id}: writeMessage?/umessage? round-trip failed"
      pure (some bs)
    | some inp =>
      match rawAttrToDecoded? inp with
      | none => pure none
      | some da =>
        let wm : WireMessage := { attributes := da, payload := payOpt }
        let some bs := writeMessage? wm
          | throw s!"umessage {id}: unexpected writeMessage?=none"
        if umessage? .current bs != some wm then
          throw s!"umessage {id}: writeMessage?/umessage? round-trip failed"
        pure (some bs)

  let encStr :=
    match optEncBytes with
    | none => "err:invalid_utf8"
    | some bs =>
      if bs.length ≤ outCap then s!"ok:{bs.length}:{fmtHexBytes bs}"
      else "err:output_too_small"

  let specDec := umessage? desc wire
  let gdDec := umessageGD desc wire
  let decStr ←
    match gdDec with
    | .ok decoded =>
      if specDec != some decoded then
        throw s!"umessage {id}: umessageGD=ok diverged from live umessage?"
      pure s!"ok:{fmtDecodedAttributes decoded.attributes}:{fmtOptBytes decoded.payload}"
    | .error .malformed =>
      if specDec.isSome then
        throw s!"umessage {id}: umessageGD=malformed but live umessage?=some"
      pure "err:malformed"
    | .error .outOfRange =>
      if specDec.isSome then
        throw s!"umessage {id}: umessageGD=outOfRange but live umessage?=some"
      pure "err:out_of_range"
    | .error .authorityTooLong =>
      pure "err:authority_too_long"
    | .error .depthExceeded =>
      pure "err:depth_exceeded"
    | .error e =>
      throw s!"umessage {id}: unexpected umessageGD error {decodeFailName e}"

  let copyFails :=
    payOpt.any (fun (p : Bytes) => decide (p.length > msgPayloadCap)) ||
    inpOpt.any attrInputExceedsCap

  let codecEncStr :=
    if copyFails then
      s!"copy_err:{UCode.resourceExhausted.toNat}"
    else
      match desc with
      | .packedAdapter => s!"err:{UCode.unimplemented.toNat}"
      | .current =>
        match optEncBytes with
        | none => s!"err:{UCode.invalidArgument.toNat}"
        | some bs =>
          if bs.length ≤ outCap then s!"ok:{bs.length}:{fmtHexBytes bs}"
          else s!"err:{UCode.resourceExhausted.toNat}"

  -- Match exact `ProtobufMessageCodec::decode_into` check order:
  -- 1. `read_message_fields` -> 2. `payload.len() > PAYLOAD_CAP` -> 3. `finalize_into_owned_attributes`.
  let codecDecStr :=
    match readMessageGD desc wire.length ({}, none) wire with
    | .error e => s!"err:{decodeFailStatus e}"
    | .ok (acc, pay) =>
      if pay.any (fun (p : Bytes) => decide (p.length > msgPayloadCap)) then
        s!"err:{UCode.resourceExhausted.toNat}"
      else
        match finalizeAttributesGD desc acc with
        | .error e => s!"err:{decodeFailStatus e}"
        | .ok da =>
          if (kind? da.kind).isNone then
            s!"err:{UCode.invalidArgument.toNat}"
          else if decodedAttrExceedsCap da then
            s!"err:{UCode.resourceExhausted.toNat}"
          else
            s!"ok:{fmtDecodedAttributes da}:{fmtOptBytes pay}"

  return s!"umessage {id} {encStr} {decStr} {codecEncStr} {codecDecStr}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "varint" => evalVarint tokens
  | "uuid" => evalUuid tokens
  | "status" => evalStatus tokens
  | "uuri_current" => evalUUriCurrent tokens
  | "uuri_packed_adapter" => evalUUriPackedAdapter tokens
  | "uattributes" => evalUAttributes tokens
  | "umessage" => evalUMessage tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpWireProtobufDrt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpWireProtobufDrt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
