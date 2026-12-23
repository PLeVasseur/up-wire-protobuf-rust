-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Decode

/-!
# One field at a time

Each profile decoder reads a key and then processes one field. `keyStep` is that key read in the
form returned by `read_tag`. The step lemmas restate one iteration of `anyEnvelopeGD` and
`readStatusGD` as a key read, a field step and the recursive call, which is the shape of the Rust
loops. Ported from the C3 status/uri candidate, status part only.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Basics.Proto
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

/-- Read a valid key, then continue with its number and the remaining bytes. -/
def keyStep {β : Type} (L : Bytes) (g : Nat → Bytes → Decoded β) : Decoded β :=
  match (readVar 5 L).filter (fun q => keyValid q.1) with
  | none => .error .malformed
  | some (key, rest) => g key rest

/-- One `Any` field. -/
def anyStep (field wt : Nat) (rest : Bytes) : Decoded Bytes :=
  if field = 1 then do
    let (bs, after) ← blockStep wt rest
    check (string? bs).isSome
    pure after
  else if field = 2 then do
    let (_, after) ← blockStep wt rest
    pure after
  else skipGD field wt rest

/-- One `UStatus` field. -/
def statusStep (s : UStatus) (field wt : Nat) (rest : Bytes) : Decoded (UStatus × Bytes) :=
  if field = 1 then do
    check (wt == 0)
    let (n, after) ← need (readU64 rest)
    let code ← codeGD n
    pure ({ s with code }, after)
  else if field = 2 then do
    let (sbs, after) ← blockStep wt rest
    let text ← need (string? sbs)
    pure ({ s with message := some text }, after)
  else if field = 3 then do
    let (dbs, after) ← blockStep wt rest
    anyValidGD dbs
    pure ({ s with details := s.details ++ [dbs] }, after)
  else do
    let after ← skipGD field wt rest
    pure (s, after)

theorem keyStep_some {β : Type} {L : Bytes} {key : Nat} {rest : Bytes} (g : Nat → Bytes → Decoded β)
    (h : (readVar 5 L).filter (fun q => keyValid q.1) = some (key, rest)) :
    keyStep L g = g key rest := by
  simp [keyStep, h]

theorem keyStep_none {β : Type} {L : Bytes} (g : Nat → Bytes → Decoded β)
    (h : (readVar 5 L).filter (fun q => keyValid q.1) = none) :
    keyStep L g = .error .malformed := by
  simp [keyStep, h]

theorem anyEnvelopeGD_step (k : Nat) (x : UInt8) (xs : Bytes) :
    anyEnvelopeGD (k + 1) (x :: xs) =
      keyStep (x :: xs) (fun key rest =>
        anyStep (key / 8) (key % 8) rest >>= fun after => anyEnvelopeGD k after) := by
  unfold keyStep
  rw [anyEnvelopeGD]
  cases hv : readVar 5 (x :: xs) with
  | none => rfl
  | some p =>
    obtain ⟨key, rest⟩ := p
    cases hk : keyValid key
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]
    · simp only [need, check, hk, Option.filter, ↓reduceIte, Bind.bind, Except.bind]
      unfold anyStep
      by_cases h1 : key / 8 = 1
      · by_cases hw : key % 8 = 2
        · cases hb : readBlock rest with
          | none => simp [h1, hw, hb, Bind.bind, Except.bind, need, blockStep]
          | some q => cases hs : (string? q.1).isSome <;> simp [h1, hw, hb, hs, Bind.bind, Except.bind, Pure.pure, Except.pure, need, check, blockStep]
        · simp [h1, hw, Bind.bind, Except.bind, blockStep]
      · by_cases h2 : key / 8 = 2
        · by_cases hw : key % 8 = 2
          · cases hb : readBlock rest <;> simp [h2, hw, hb, Bind.bind, Except.bind, Pure.pure, Except.pure, need, blockStep]
          · simp [h2, hw, Bind.bind, Except.bind, blockStep]
        · simp only [h1, h2, ↓reduceIte]

theorem readStatusGD_step (k : Nat) (s : UStatus) (x : UInt8) (xs : Bytes) :
    readStatusGD (k + 1) s (x :: xs) =
      keyStep (x :: xs) (fun key rest =>
        statusStep s (key / 8) (key % 8) rest >>= fun p => readStatusGD k p.1 p.2) := by
  unfold keyStep
  rw [readStatusGD]
  cases hv : readVar 5 (x :: xs) with
  | none => rfl
  | some p =>
    obtain ⟨key, rest⟩ := p
    cases hk : keyValid key
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]
    · simp only [need, check, hk, Option.filter, ↓reduceIte, Bind.bind, Except.bind]
      unfold statusStep
      by_cases h1 : key / 8 = 1
      · by_cases hw : key % 8 = 0
        · cases hu : readU64 rest with
          | none => simp [h1, hw, Bind.bind, Except.bind, need, check]
          | some q => cases hc : codeGD q.1 <;> simp [h1, hw, hc, Bind.bind, Except.bind, Pure.pure, Except.pure, need, check]
        · simp [h1, hw, Bind.bind, Except.bind, check]
      · by_cases h2 : key / 8 = 2
        · by_cases hw : key % 8 = 2
          · cases hb : readBlock rest with
            | none => simp [h2, hw, hb, Bind.bind, Except.bind, need, blockStep]
            | some q => cases hs : string? q.1 <;> simp [h2, hw, hb, hs, Bind.bind, Except.bind, Pure.pure, Except.pure, need, blockStep]
          · simp [h2, hw, Bind.bind, Except.bind, blockStep]
        · by_cases h3 : key / 8 = 3
          · by_cases hw : key % 8 = 2
            · cases hb : readBlock rest with
              | none => simp [h3, hw, hb, Bind.bind, Except.bind, need, blockStep]
              | some q => cases ha : anyValidGD q.1 <;> simp [h3, hw, hb, ha, Bind.bind, Except.bind, Pure.pure, Except.pure, need, blockStep]
            · simp [h3, hw, Bind.bind, Except.bind, blockStep]
          · simp only [h1, h2, h3, ↓reduceIte]
            cases hs : skipGD (key / 8) (key % 8) rest <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

end UpWireProtobufCore
