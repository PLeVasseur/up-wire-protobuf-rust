-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Protobuf

/-!
# GD-1 group skipping at frozen Commit 9

The frozen scanner uses input length as fuel and an unbounded list of
field numbers. This wrapper keeps the same transitions but distinguishes
a valid start key beyond depth 64 from an ordinary malformed input.
`skipGroups_eq` characterizes the result on every input, including runs
that cross the bound and subsequently would have failed anyway.
-/

namespace UpWireProtobufCore.GD1

open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf

/-- The outer Option represents malformed input. The two present outcomes
are kept distinct even when the frozen scanner would later fail. -/
inductive Scan where
  | remainder (bytes : Bytes)
  | GroupDepthExceeded
  deriving DecidableEq

/-- `GD-1`: the largest number of simultaneously open unknown groups. -/
def maxDepth : Nat := 64

/-- `Proto.skipGroups` with the `GD-1` guard: a start-group may open only while fewer than
`maxDepth` groups are open. -/
def skipGroups : Nat → List Nat → Bytes → Option Scan
  | _, [], xs => some (.remainder xs)
  | 0, _ :: _, _ => none
  | fuel + 1, openField :: stack, bs => do
    let (key, rest) ← readVar 5 bs
    guard (keyValid key)
    let f := key / 8
    let wt := key % 8
    match wt with
    | 0 => let (_, after) ← readU64 rest; skipGroups fuel (openField :: stack) after
    | 1 => if 8 ≤ rest.length then skipGroups fuel (openField :: stack) (rest.drop 8) else none
    | 2 => let (_, after) ← readBlock rest; skipGroups fuel (openField :: stack) after
    | 3 =>
      if (openField :: stack).length < maxDepth then skipGroups fuel (f :: openField :: stack) rest
      else some .GroupDepthExceeded
    | 4 => if f = openField then skipGroups fuel stack rest else none
    | 5 => if 4 ≤ rest.length then skipGroups fuel (openField :: stack) (rest.drop 4) else none
    | _ => none

/-- `Proto.skipFieldValue` over the `GD-1` scanner. -/
def skipFieldValue (field wireType : Nat) (xs : Bytes) : Option Scan :=
  match wireType with
  | 0 => (readU64 xs).map (fun p => .remainder p.2)
  | 1 => if 8 ≤ xs.length then some (.remainder (xs.drop 8)) else none
  | 2 => (readBlock xs).map (fun p => .remainder p.2)
  | 3 => skipGroups xs.length [field] xs
  | 5 => if 4 ≤ xs.length then some (.remainder (xs.drop 4)) else none
  | _ => none

/-! ## Exact characterization -/

/-- The frozen scanner's run from this state never opens a group while 64 are already open. -/
def fits : Nat → List Nat → Bytes → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => true
  | fuel + 1, openField :: stack, bs =>
    match readVar 5 bs with
    | none => true
    | some (key, rest) =>
      if keyValid key then
        match key % 8 with
        | 0 => match readU64 rest with
          | none => true
          | some (_, after) => fits fuel (openField :: stack) after
        | 1 => if 8 ≤ rest.length then fits fuel (openField :: stack) (rest.drop 8) else true
        | 2 => match readBlock rest with
          | none => true
          | some (_, after) => fits fuel (openField :: stack) after
        | 3 => decide ((openField :: stack).length < maxDepth) &&
            fits fuel (key / 8 :: openField :: stack) rest
        | 4 => if key / 8 = openField then fits fuel stack rest else true
        | 5 => if 4 ≤ rest.length then fits fuel (openField :: stack) (rest.drop 4) else true
        | _ => true
      else true

/-- `GD-1` is exactly the frozen scanner on runs that stay within 64 open groups, and refuses
every other run: it neither accepts anything new nor changes any accepted result. -/
theorem skipGroups_eq : ∀ (fuel : Nat) (stack : List Nat) (bs : Bytes),
    skipGroups fuel stack bs = if fits fuel stack bs then
      (Protobuf.skipGroups fuel stack bs).map Scan.remainder else some .GroupDepthExceeded
  | _, [], bs => by simp [skipGroups, Protobuf.skipGroups, fits]
  | 0, _ :: _, _ => by simp [skipGroups, Protobuf.skipGroups, fits]
  | fuel + 1, o :: stack, bs => by
    have ih := skipGroups_eq fuel
    have hf : (failure : Option Unit) = none := rfl
    unfold skipGroups Protobuf.skipGroups fits
    cases hv : readVar 5 bs with
    | none => simp
    | some p =>
      obtain ⟨key, rest⟩ := p
      by_cases hk : keyValid key = true
      · simp only [hk, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
        generalize key % 8 = wt
        match wt with
        | 0 =>
          cases hu : readU64 rest with
          | none => simp
          | some q => simp only [Option.bind_some]; exact ih _ _
        | 1 => simp only; split <;> simp [ih]
        | 2 =>
          cases hu : readBlock rest with
          | none => simp
          | some q => simp only [Option.bind_some]; exact ih _ _
        | 3 =>
          simp only
          by_cases hd : (o :: stack).length < maxDepth
          · simp only [hd, decide_true, Bool.true_and, ↓reduceIte]
            exact ih _ _
          · simp only [hd, decide_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
        | 4 => simp only; split <;> simp [ih]
        | 5 => simp only; split <;> simp [ih]
        | n + 6 => simp
      · simp [hk, hf, guard]

/-- Transfer the exact scanner equivalence to every wire type. -/
theorem skipFieldValue_eq (field wt : Nat) (xs : Bytes) :
    skipFieldValue field wt xs =
      if wt = 3 ∧ fits xs.length [field] xs = false then some .GroupDepthExceeded
      else (Protobuf.skipFieldValue field wt xs).map Scan.remainder := by
  match wt with
  | 0 | 2 => simp [skipFieldValue, Protobuf.skipFieldValue, Option.map_map, Function.comp_def]
  | 1 | 5 => simp [skipFieldValue, Protobuf.skipFieldValue]
  | 3 =>
    simp only [skipFieldValue, Protobuf.skipFieldValue, skipGroups_eq]
    cases fits xs.length [field] xs <;> simp
  | 4 | _ + 6 => simp [skipFieldValue, Protobuf.skipFieldValue]

/-! ## The bound is exact -/

/-- `n` nested start-groups of field 5 after the outer start key, then `n + 1` end-groups. -/
def nested (n : Nat) : Bytes := List.replicate n 43 ++ List.replicate (n + 1) 44

private theorem readVar5_43 (rest : Bytes) : readVar 5 (43 :: rest) = some (43, rest) := rfl

private theorem readVar5_44 (rest : Bytes) : readVar 5 (44 :: rest) = some (44, rest) := rfl

private theorem keyValid_43 : keyValid 43 = true := by decide

private theorem keyValid_44 : keyValid 44 = true := by decide

private theorem skipGroups_close : ∀ (n extra : Nat) (rest : Bytes),
    skipGroups (n + extra) (List.replicate n 5) (List.replicate n 44 ++ rest) =
      some (.remainder rest)
  | 0, _, rest => by simp [skipGroups]
  | n + 1, extra, rest => by
    rw [show n + 1 + extra = (n + extra) + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, skipGroups, readVar5_44, keyValid_44,
      Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
    exact skipGroups_close n extra rest

private theorem skipGroups_open_fit : ∀ (k m extra : Nat) (rest : Bytes),
    m + 1 + k ≤ maxDepth →
    skipGroups (k + (m + 1 + k) + extra) (List.replicate (m + 1) 5)
      (List.replicate k 43 ++ List.replicate (m + 1 + k) 44 ++ rest) =
      some (.remainder rest)
  | 0, m, extra, rest, _ => by
    simpa [Nat.zero_add] using skipGroups_close (m + 1) extra rest
  | k + 1, m, extra, rest, h => by
    have hlt : m + 1 < maxDepth := by omega
    rw [show k + 1 + (m + 1 + (k + 1)) + extra = (k + (m + 1 + 1 + k) + extra) + 1 by omega]
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, skipGroups]
    simp only [readVar5_43, keyValid_43, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte,
      Option.pure_def, List.length_cons, List.length_replicate, hlt]
    have hrec := skipGroups_open_fit k (m + 1) extra rest (by omega)
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private theorem skipGroups_open_exceed : ∀ (k m extra : Nat) (rest : Bytes),
    m + 1 ≤ maxDepth →
    maxDepth < m + 1 + k →
    skipGroups (k + extra) (List.replicate (m + 1) 5) (List.replicate k 43 ++ rest) =
      some .GroupDepthExceeded
  | 0, m, _, _, hle, hgt => by omega
  | k + 1, m, extra, rest, hle, hgt => by
    rw [show k + 1 + extra = (k + extra) + 1 by omega]
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, skipGroups]
    simp only [readVar5_43, keyValid_43, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte,
      Option.pure_def, List.length_cons, List.length_replicate]
    by_cases hlt : m + 1 < maxDepth
    · simp only [hlt, ↓reduceIte]
      have hrec := skipGroups_open_exceed k (m + 1) extra rest (by omega) (by omega)
      simpa [List.replicate_succ] using hrec
    · simp only [hlt, ↓reduceIte]

private theorem proto_skipGroups_close : ∀ (n extra : Nat) (rest : Bytes),
    Protobuf.skipGroups (n + extra) (List.replicate n 5) (List.replicate n 44 ++ rest) =
      some rest
  | 0, _, rest => by simp [Protobuf.skipGroups]
  | n + 1, extra, rest => by
    rw [show n + 1 + extra = (n + extra) + 1 by omega]
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, Protobuf.skipGroups]
    simp only [readVar5_44, keyValid_44, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte,
      Option.pure_def]
    exact proto_skipGroups_close n extra rest

private theorem proto_skipGroups_open : ∀ (k m extra : Nat) (rest : Bytes),
    Protobuf.skipGroups (k + (m + 1 + k) + extra) (List.replicate (m + 1) 5)
      (List.replicate k 43 ++ List.replicate (m + 1 + k) 44 ++ rest) =
      some rest
  | 0, m, extra, rest => by
    simpa [Nat.zero_add] using proto_skipGroups_close (m + 1) extra rest
  | k + 1, m, extra, rest => by
    rw [show k + 1 + (m + 1 + (k + 1)) + extra = (k + (m + 1 + 1 + k) + extra) + 1 by omega]
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      Protobuf.skipGroups]
    simp only [readVar5_43, keyValid_43, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte,
      Option.pure_def]
    have hrec := proto_skipGroups_open k (m + 1) extra rest
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- Depth 64 (63 nested inside the outer group) is accepted, with nothing left over. -/
theorem depth64_accepted : skipFieldValue 5 3 (nested 63) = some (.remainder []) := by
  have h := skipGroups_open_fit 63 0 0 [] (by decide)
  simpa [skipFieldValue, nested, maxDepth] using h

/-- Depth 65 is refused by `GD-1`. -/
theorem depth65_refused : skipFieldValue 5 3 (nested 64) = some .GroupDepthExceeded := by
  have h := skipGroups_open_exceed 64 0 65 (List.replicate 65 44) (by decide) (by decide)
  simpa [skipFieldValue, nested, maxDepth] using h

/-- The frozen scanner accepts depth 65: this is the only disagreement region. -/
theorem depth65_frozen_accepts : Protobuf.skipFieldValue 5 3 (nested 64) = some [] := by
  have h := proto_skipGroups_open 64 0 0 []
  simpa [Protobuf.skipFieldValue, nested] using h

end UpWireProtobufCore.GD1
