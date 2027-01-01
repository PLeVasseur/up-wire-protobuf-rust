-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.GD1

/-!
# The `UUID` message decoder under GD-1

`GD1.readWords` is the pinned `Proto.readWords` with every unknown field skipped by the GD-1
scanner (`GD1.skipFieldValue`). Its outer `Option` is malformed input and `some none` is the GD-1
resource refusal. `readWords_sound` is the disposition the C5 handoff requires: GD-1 never accepts
a new message or changes a decoded value, every malformed refusal is a refusal of the frozen
`Proto.uuid?`, and the only other outcome is the depth refusal (`readWords_trichotomy`).
-/

namespace UpWireProtobufCore.GD1


open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf

/-- `Proto.readWords` over the GD-1 scanner. -/
def readWords : Nat → UUID → Bytes → Option (Option UUID)
  | _, id, [] => some (some id)
  | 0, _, _ :: _ => none
  | fuel + 1, id, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 1)
      let (n, after) ← takeWord 8 rest
      readWords fuel { id with msb := Fin.ofNat _ n } after
    else if field = 2 then
      guard (wt = 1)
      let (n, after) ← takeWord 8 rest
      readWords fuel { id with lsb := Fin.ofNat _ n } after
    else
      match skipFieldValue field wt rest with
      | none => none
      | some .GroupDepthExceeded => some none
      | some (.remainder after) => readWords fuel id after

/-- `Proto.uuid?` over the GD-1 scanner. -/
def uuid? (bs : Bytes) : Option (Option UUID) := readWords bs.length ⟨0, 0⟩ bs

/-- GD-1 only refuses more: a decoded value is the frozen decoder's value, and a malformed
refusal is a frozen refusal. -/
theorem readWords_sound : ∀ (fuel : Nat) (id : UUID) (bs : Bytes),
    (∀ u, readWords fuel id bs = some (some u) → Protobuf.readWords fuel id bs = some u) ∧
    (readWords fuel id bs = none → Protobuf.readWords fuel id bs = none)
  | _, id, [] => by simp [readWords, Protobuf.readWords]
  | 0, _, _ :: _ => by simp [readWords, Protobuf.readWords]
  | fuel + 1, id, x :: xs => by
    have ih := readWords_sound fuel
    have hf : (failure : Option Unit) = none := rfl
    simp only [readWords, Protobuf.readWords]
    cases hv : readVar 5 (x :: xs) with
    | none => simp
    | some p =>
      obtain ⟨key, rest⟩ := p
      by_cases hk : keyValid key = true
      · simp only [hk, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
        by_cases h1 : key / 8 = 1
        · simp only [h1, ↓reduceIte]
          by_cases hw : key % 8 = 1
          · simp only [hw, ↓reduceIte, Option.bind_some]
            cases ht : takeWord 8 rest with
            | none => simp
            | some q => exact ih _ _
          · simp [hw, hf]
        · by_cases h2 : key / 8 = 2
          · simp only [h2, ↓reduceIte]
            by_cases hw : key % 8 = 1
            · simp only [hw, ↓reduceIte, Option.bind_some]
              cases ht : takeWord 8 rest with
              | none => simp
              | some q => exact ih _ _
            · simp [hw, hf]
          · simp only [h1, h2, ↓reduceIte]
            rw [skipFieldValue_eq]
            by_cases hd : key % 8 = 3 ∧ fits rest.length [key / 8] rest = false
            · simp [hd]
            · simp only [hd, ↓reduceIte]
              cases hs : Protobuf.skipFieldValue (key / 8) (key % 8) rest with
              | none => simp
              | some after => simp only [Option.map_some, Option.bind_some]; exact ih id after
      · simp [hk, hf, guard]

/-- Every GD-1 outcome is a frozen success with the same value, a frozen refusal, or the
GD-1 depth refusal. -/
theorem readWords_trichotomy (fuel : Nat) (id : UUID) (bs : Bytes) :
    (∃ u, readWords fuel id bs = some (some u) ∧ Protobuf.readWords fuel id bs = some u) ∨
    (readWords fuel id bs = none ∧ Protobuf.readWords fuel id bs = none) ∨
    readWords fuel id bs = some none := by
  have h := readWords_sound fuel id bs
  cases hr : readWords fuel id bs with
  | none => exact .inr (.inl ⟨rfl, h.2 hr⟩)
  | some o =>
    cases o with
    | none => exact .inr (.inr rfl)
    | some u => exact .inl ⟨u, rfl, h.1 u hr⟩

/-- One `readWords` step after a valid key: field `f`, wire type `wt`, body `rest`. -/
def rwStep (fuel : Nat) (id : UUID) (f wt : Nat) (rest : Bytes) : Option (Option UUID) :=
  if f = 1 then
    if wt = 1 then (takeWord 8 rest).bind fun p => readWords fuel { id with msb := Fin.ofNat _ p.1 } p.2
    else none
  else if f = 2 then
    if wt = 1 then (takeWord 8 rest).bind fun p => readWords fuel { id with lsb := Fin.ofNat _ p.1 } p.2
    else none
  else
    match skipFieldValue f wt rest with
    | none => none
    | some .GroupDepthExceeded => some none
    | some (.remainder after) => readWords fuel id after

theorem readWords_step (fuel : Nat) (id : UUID) (x : UInt8) (xs : Bytes) :
    readWords (fuel + 1) id (x :: xs) =
      ((readVar 5 (x :: xs)).filter (fun q => keyValid q.1)).bind
        (fun q => rwStep fuel id (q.1 / 8) (q.1 % 8) q.2) := by
  have hf : (failure : Option Unit) = none := rfl
  rw [readWords]
  cases hv : readVar 5 (x :: xs) with
  | none => simp
  | some q =>
    obtain ⟨key, rest⟩ := q
    by_cases hk : keyValid key = true
    · simp only [hk, Option.bind_eq_bind, Option.bind_some, Option.filter, ↓reduceIte, guard,
        Option.pure_def, rwStep]
      by_cases h1 : key / 8 = 1
      · by_cases hw : key % 8 = 1 <;> simp [h1, hw, hf]
      · by_cases h2 : key / 8 = 2
        · by_cases hw : key % 8 = 1 <;> simp [h2, hw, hf]
        · simp [h1, h2]
    · simp [hk, guard, hf, Option.filter]

end UpWireProtobufCore.GD1
