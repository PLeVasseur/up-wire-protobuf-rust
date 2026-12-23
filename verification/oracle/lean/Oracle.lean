-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Basics.Proto
import UPProtocol.Spec.Basics.Hex
import UpWireProtobufCore.GD1
import UpWireProtobufCore.UuidSpec
import UpWireProtobufCore.StatusGD

/-! G10 oracle for `up-wire-protobuf-core` C2 + C3: direct evaluation of the pinned `up-spec-lean4`
specification (`695061f`, `Basics/Proto.lean`). Neither Aeneas nor any Rust model is imported.

C3 adds the `UUID` and `UStatus` codecs. The decoders are `GD1.uuid?` and `Messages.statusGD`,
the pinned `Proto.uuid?` / `Proto.status?` with unknown fields skipped by the same GD-1 scanner
(`GD1.readWords_sound`, `Messages.statusGD_agrees`: they only refuse more). The encoders are the
pinned `Proto.uuid` and `Messages.writeStatusGD`, the pinned `Proto.writeStatus?` with the GD-1
`Any` check (`Messages.writeStatusGD_frozen`).

For the C2 primitives, the wire operations come from the pinned specification.
The C2 skip operations additionally use `GD1.fits` to enforce at most 64 open groups.
`GD1.skipGroups_eq` and `GD1.skipFieldValue_eq` connect the guarded scanner to
the specification. The C3 operations use the profiles described above. -/
open UPProtocol UPProtocol.Basics UPProtocol.Basics.Proto UpWireProtobufCore

namespace Oracle

def nybble (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Hex vector argument (`-` is empty). -/
def bytes (s : String) : Bytes :=
  let rec parse : List Char → Bytes
    | a :: b :: tail => UInt8.ofNat (16 * nybble a + nybble b) :: parse tail
    | _ => []
  if s == "-" then [] else parse s.toList

def hexOf (xs : Bytes) : String :=
  if xs.isEmpty then "-" else String.ofList (xs.flatMap fun b => Hex.digits true 2 b.toNat)

def consumed (bs rest : Bytes) : Nat := bs.length - rest.length

/-- One start/end key of a single-byte field number. -/
def startKey (f : Nat) : UInt8 := UInt8.ofNat (f * 8 + 3)
def endKey (f : Nat) : UInt8 := UInt8.ofNat (f * 8 + 4)

/-- Constructed group bodies (after the outer start key of field `f`), shared with `runner.rs`. -/
def nest (d v f : Nat) : Bytes :=
  match v with
  | 0 => List.replicate d (startKey f) ++ List.replicate (d + 1) (endKey f)
  | 1 => List.replicate d (startKey f) ++ List.replicate d (endKey f)
  | 2 => List.replicate d (startKey f) ++ List.replicate d (endKey f) ++ [endKey (f + 1)]
  | 3 => List.replicate d (startKey f) ++ List.replicate (d + 1) (endKey f) ++ [8, 1]
  | _ => (List.replicate d [startKey f, UInt8.ofNat (f * 8), 1]).flatten ++ [UInt8.ofNat (f * 8), 1] ++
      List.replicate (d + 1) (endKey f)

/-- `skipGroups len [f]` under the `GD-1` bound. -/
def guardedGroup (f : Nat) (bs : Bytes) : Option GD1.Scan :=
  if GD1.fits bs.length [f] bs then (skipGroups bs.length [f] bs).map GD1.Scan.remainder
  else some .GroupDepthExceeded

/-- `skipFieldValue f wt` under the `GD-1` bound. -/
def guardedField (f wt : Nat) (bs : Bytes) : Option GD1.Scan :=
  if wt = 3 ∧ GD1.fits bs.length [f] bs = false then some .GroupDepthExceeded
  else (skipFieldValue f wt bs).map GD1.Scan.remainder

/-- `(value, branch)` of a guarded scan. -/
def scan (bs : Bytes) : Option GD1.Scan → String × String
  | none => ("malformed", "malformed")
  | some .GroupDepthExceeded => ("depth", "depth")
  | some (.remainder r) => (toString (consumed bs r), "ok")

def varRow (bs : Bytes) : Option (Nat × Bytes) → String
  | some (v, rest) => s!"value={v}\tsize={consumed bs rest}\tbranch=ok"
  | none => "value=none\tsize=none\tbranch=none"

def keyRow (k : Nat) : String :=
  if keyValid k then s!"field={k / 8}\twire={k % 8}\traw={k}\tbranch=some"
  else "field=none\twire=none\traw=none\tbranch=none"

/-- A `GD1.uuid?` outcome. -/
def uuidRow : Option (Option UUID) → String
  | some (some u) => s!"msb={u.msb.val}\tlsb={u.lsb.val}\tbranch=ok"
  | some none => "msb=none\tlsb=none\tbranch=depth"
  | none => "msb=none\tlsb=none\tbranch=malformed"

def outBranch {α : Type} : Messages.Decoded α → String
  | .ok _ => "ok"
  | .error .malformed => "malformed"
  | .error .outOfRange => "out_of_range"
  | .error .depthExceeded => "depth"

/-- The observed fields of a `Messages.statusGD` outcome, selecting detail `i`. -/
def statusFields (i : Nat) : Messages.Decoded UStatus → String
  | .ok s =>
    let msg := match s.message with | some m => hexOf m.toUTF8.toList | none => "absent"
    let sel := match s.details[i]? with | some d => hexOf d | none => "absent"
    let all := if s.details.isEmpty then "none" else "/".intercalate (s.details.map hexOf)
    s!"code={s.code.toInt}\tmsg={msg}\tcount={s.details.length}\tsel={sel}\tdetails={all}"
  | _ => "code=none\tmsg=none\tcount=none\tsel=none\tdetails=none"

/-- The refusal of an encoder whose buffer is one byte too short for `enc`. -/
def shortRow (enc : Bytes) : String := if enc.isEmpty then "empty" else "too_small"

/-- The first detail that is not a GD-1 `Any` envelope, with its position and the reason. -/
def firstInvalid (ds : List Bytes) : String :=
  match ds.zipIdx.findSome? (fun (d, i) => match Messages.anyValidGD d with
    | .ok _ => none
    | r => some s!"invalid_detail/{i}/{outBranch r}") with
  | some r => r
  | none => "none"

def statusRow (i : Nat) (o : Messages.Decoded UStatus) : String := s!"{statusFields i o}\tbranch={outBranch o}"

/-- Constructed messages and `Any` details, shared with `runner.rs`. -/
def message : Nat → Option Bytes
  | 0 => none
  | 1 => some []
  | 2 => some [0x6f, 0x6b]
  | 3 => some [0x68, 0xc3, 0xa9, 0x6c, 0x6c, 0x6f]
  | 4 => some [0xff]
  | _ => some [0xed, 0xa0, 0x80]

def anyX : Bytes := [0x0a, 0x01, 0x78, 0x12, 0x02, 0x01, 0x02]
def anyEmpty : Bytes := [0x0a, 0x00]
def anyBadUrl : Bytes := [0x0a, 0x01, 0xff]
def anyDeep (n : Nat) : Bytes := List.replicate n 0x2b ++ List.replicate n 0x2c
def anyUnknown : Bytes := [0x18, 0x05, 0x2b, 0x2c, 0x12, 0x00]

def details : Nat → List Bytes
  | 0 => []
  | 1 => [anyX]
  | 2 => [anyX, anyEmpty]
  | 3 => [anyBadUrl]
  | 4 => [anyDeep 65]
  | 5 => [anyUnknown, anyDeep 64]
  | _ => [anyEmpty, anyBadUrl]

/-- The wire bytes of a constructed status: the code (elided when zero), the message and the
details as length-delimited fields. -/
def wire (code : Int) (m : Option Bytes) (ds : List Bytes) : Bytes :=
  (if code = 0 then [] else 8 :: int32Bytes (Int32.ofInt code)) ++
    (m.map (block 18)).getD [] ++ ds.flatMap (block 26)

def run (op : String) (args : List String) : String :=
  match op, args with
  | "read_varint", [s] => varRow (bytes s) (readU64 (bytes s))
  | "read_varint5", [s] => varRow (bytes s) (readVar 5 (bytes s))
  | "read_uint32", [s] =>
    let bs := bytes s
    match readVar 5 bs with
    | none => "value=none\tsize=none\tbranch=malformed"
    | some (n, rest) =>
      if n < 2 ^ 32 then s!"value={n}\tsize={consumed bs rest}\tbranch=ok"
      else "value=none\tsize=none\tbranch=out_of_range"
  | "write_varint", [n] =>
    let enc := varint 10 n.toNat!
    let br := if enc.length = 1 then "len1" else if enc.length = 10 then "len10" else "multi"
    s!"bytes={hexOf enc}\tlen={enc.length}\ttail=zero\tbranch={br}"
  | "read_length_delimited", [s] =>
    let bs := bytes s
    match readBlock bs with
    | some (body, rest) =>
      s!"header={consumed bs rest - body.length}\tbody={hexOf body}\tsize={consumed bs rest}\t" ++
        s!"branch={if body.isEmpty then "empty" else "ok"}"
    | none => "header=none\tbody=none\tsize=none\tbranch=none"
  | "is_valid_field_key", [k] =>
    if keyValid k.toNat! then "valid=1\tbranch=valid" else "valid=0\tbranch=invalid"
  | "wiretag_new", [f, w] =>
    if w.toNat! < 8 then keyRow (8 * f.toNat! + w.toNat!)
    else "field=none\twire=none\traw=none\tbranch=none"
  | "from_raw_key", [k] => keyRow k.toNat!
  | "read_tag", [s] =>
    let bs := bytes s
    match (readVar 5 bs).filter (fun q => keyValid q.1) with
    | some (k, rest) => s!"field={k / 8}\twire={k % 8}\traw={k}\tsize={consumed bs rest}\tbranch=some"
    | none => "field=none\twire=none\traw=none\tsize=none\tbranch=none"
  | "wiretype_from_raw", [c] =>
    let c := c.toNat!
    if c < 6 then s!"code={c}\tbranch=some" else "code=none\tbranch=none"
  | "skip_field", [f, w, s] =>
    let bs := bytes s
    let (v, br) := scan bs (guardedField f.toNat! w.toNat! bs)
    s!"size={v}\tbranch={br}"
  | "skip_group", [f, s] =>
    let bs := bytes s
    let (v, br) := scan bs (guardedGroup f.toNat! bs)
    s!"size={v}\tbranch={br}"
  | "skip_nest", [d, v, f] =>
    let f := f.toNat!
    let bs := nest d.toNat! v.toNat! f
    let (g, br) := scan bs (guardedGroup f bs)
    let (sf, _) := scan bs (guardedField f 3 bs)
    s!"input={hexOf bs}\tgroup={g}\tfield={sf}\tbranch={br}"
  | "uuid_decode", [s] => uuidRow (GD1.uuid? (bytes s))
  | "uuid_encode", [m, l] =>
    let id : UUID := ⟨Fin.ofNat _ m.toNat!, Fin.ofNat _ l.toNat!⟩
    let enc := uuid id
    let br := if enc.length = 0 then "len0" else if enc.length = 9 then "len9" else "len18"
    let back := match GD1.uuid? enc with
      | some (some u) => s!"{u.msb.val}/{u.lsb.val}"
      | _ => "none"
    s!"bytes={hexOf enc}\tlen={enc.length}\tshort={shortRow enc}\tdecoded={back}\tbranch={br}"
  | "uuid_nest", [d, v, f] =>
    let f := f.toNat!
    let bs := [startKey f] ++ nest d.toNat! v.toNat! f ++ [9, 1, 0, 0, 0, 0, 0, 0, 0]
    s!"input={hexOf bs}\t{uuidRow (GD1.uuid? bs)}"
  | "status_decode", [s, i] =>
    let observe := fun (bs : Bytes) (idx : Nat) =>
      s!"input={hexOf bs}\t{statusRow idx (Messages.statusGD bs)}"
    match s, i with
    | _, "0" => observe (bytes s) 0
    | _, "1" => observe (bytes s) 1
    | _, "2" => observe (bytes s) 2
    | "-", "3" => observe (8 :: varint 10 2147483648) 0
    | "-", "4" => observe (8 :: varint 10 4294967295) 0
    | "-", "5" => observe (8 :: varint 10 18446744071562067967) 0
    | _, _ => "invalid=selector\tbranch=invalid"
  | "status_build", [c, mv, dv, i] =>
    let code := c.toInt!
    let m := message mv.toNat!
    let ds := details dv.toNat!
    let w := wire code m ds
    let write := fun (t : Option String) =>
      match Messages.writeStatusGD { code := Int32.ofInt code, message := t, details := ds } with
      | some e => (hexOf e, shortRow e)
      | none => (firstInvalid ds, "none")
    let (enc, short) := match m with
      | none => write none
      | some mb => match string? mb with
        | none => ("not_utf8", "none")
        | some text => write (some text)
    s!"wire={hexOf w}\t{statusFields i.toNat! (Messages.statusGD w)}\tenc={enc}\tshort={short}\tbranch={outBranch (Messages.statusGD w)}"
  | _, _ => "invalid=vector\tbranch=invalid"

end Oracle

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := String.ofList (line.toList.filter (· != (Char.ofNat 10)))
  match line.splitOn "\t" with
  | cid :: op :: args => stdout.putStrLn s!"{cid}\t{op}\t{Oracle.run op args}"
  | _ => pure ()
  loop stdin stdout

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0
