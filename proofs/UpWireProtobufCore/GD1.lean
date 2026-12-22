-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Basics.Proto

/-!
# GD-1 group skipping at frozen Commit 9

The frozen scanner uses input length as fuel and an unbounded list of
field numbers. This wrapper keeps the same transitions but distinguishes
a valid start key beyond depth 64 from an ordinary malformed input.
`skipGroups_eq` characterizes the result on every input, including runs
that cross the bound and subsequently would have failed anyway.
-/

namespace UpWireProtobufCore.GD1

open UPProtocol.Basics UPProtocol.Basics.Proto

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
      (Proto.skipGroups fuel stack bs).map Scan.remainder else some .GroupDepthExceeded
  | _, [], bs => by simp [skipGroups, Proto.skipGroups, fits]
  | 0, _ :: _, _ => by simp [skipGroups, Proto.skipGroups, fits]
  | fuel + 1, o :: stack, bs => by
    have ih := skipGroups_eq fuel
    have hf : (failure : Option Unit) = none := rfl
    unfold skipGroups Proto.skipGroups fits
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
      else (Proto.skipFieldValue field wt xs).map Scan.remainder := by
  match wt with
  | 0 | 2 => simp [skipFieldValue, Proto.skipFieldValue, Option.map_map, Function.comp_def]
  | 1 | 5 => simp [skipFieldValue, Proto.skipFieldValue]
  | 3 =>
    simp only [skipFieldValue, Proto.skipFieldValue, skipGroups_eq]
    cases fits xs.length [field] xs <;> simp
  | 4 | _ + 6 => simp [skipFieldValue, Proto.skipFieldValue]

/-! ## The bound is exact -/

/-- `n` nested start-groups of field 5 after the outer start key, then `n + 1` end-groups. -/
def nested (n : Nat) : Bytes := List.replicate n 43 ++ List.replicate (n + 1) 44

/-- Depth 64 (63 nested inside the outer group) is accepted, with nothing left over. -/
theorem depth64_accepted : skipFieldValue 5 3 (nested 63) = some (.remainder []) := by decide +kernel

/-- Depth 65 is refused by `GD-1`. -/
theorem depth65_refused : skipFieldValue 5 3 (nested 64) = some .GroupDepthExceeded := by decide +kernel

/-- The frozen scanner accepts depth 65: this is the only disagreement region. -/
theorem depth65_frozen_accepts : Proto.skipFieldValue 5 3 (nested 64) = some [] := by
  decide +kernel

end UpWireProtobufCore.GD1
