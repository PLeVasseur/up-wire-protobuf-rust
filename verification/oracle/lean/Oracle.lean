-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Basics.Proto
import UPProtocol.Spec.Basics.Hex
import UpWireProtobufCore.GD1

/-! G10 oracle for `up-wire-protobuf-core` C2: direct evaluation of the pinned `up-spec-lean4`
specification (`695061f`, `Basics/Proto.lean`). Neither Aeneas nor any Rust model is imported.

Every result comes from `readVar`, `readU64`, `readBlock`, `varint`, `keyValid`, `skipGroups` or
`skipFieldValue`. The only local definition used is the `GD-1` profile bound `GD1.fits` (at most
64 simultaneously open groups): a start-group run that fits is the pinned scanner's result, any
other is the distinct depth refusal (`GD1.skipGroups_eq` and `GD1.skipFieldValue_eq` prove that
this is exactly the guarded scanner the Rust crate refines). -/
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
