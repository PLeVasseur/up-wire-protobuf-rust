-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.GD1

/-!
# `UStatus` decoding under the GD-1 profile

Ported from the C3 status/uri candidate (`c3-status-uri-codecs`), status part only. The frozen
decoders `anyEnvelope` and `readStatus` return `Option`. The
profile versions below keep every transition but report why a decoding failed, and they skip
unknown fields with the `GD-1` scanner. The bridge theorems state that every successful profile
result is the frozen result and that every profile failure other than `depthExceeded` is a
frozen failure. The witnesses at the end show that depth 64 is decoded and depth 65 is refused
inside a status, where the frozen decoder accepts.
-/

namespace UpWireProtobufCore.Messages

open UPProtocol.Basics UPProtocol.Wires.Protobuf

/-- Why a profile decoder failed. Only `depthExceeded` has no frozen counterpart. -/
inductive Failure where
  | malformed
  | outOfRange
  | depthExceeded
  deriving DecidableEq

abbrev Decoded (α : Type) := Except Failure α

/-- A frozen `Option` step: absence is malformed input. -/
def need {α : Type} : Option α → Decoded α
  | some a => .ok a
  | none => .error .malformed

/-- A frozen `guard`. -/
def check (b : Bool) : Decoded Unit := if b then .ok () else .error .malformed

/-- `skipFieldValue` through the `GD-1` scanner. -/
def skipGD (field wt : Nat) (xs : Bytes) : Decoded Bytes :=
  match GD1.skipFieldValue field wt xs with
  | some (.remainder r) => .ok r
  | some .GroupDepthExceeded => .error .depthExceeded
  | none => .error .malformed

/-- `anyEnvelope` with the `GD-1` scanner. -/
def anyEnvelopeGD : Nat → Bytes → Decoded Unit
  | _, [] => .ok ()
  | 0, _ :: _ => .error .malformed
  | k + 1, x :: xs => do
    let (key, rest) ← need (readVar 5 (x :: xs))
    check (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      check (wt == 2)
      let (bs, r) ← need (readBlock rest)
      check (string? bs).isSome
      anyEnvelopeGD k r
    else if field = 2 then
      check (wt == 2)
      let (_, r) ← need (readBlock rest)
      anyEnvelopeGD k r
    else
      let r ← skipGD field wt rest
      anyEnvelopeGD k r

/-- `anyValid` with the `GD-1` scanner. -/
def anyValidGD (bs : Bytes) : Decoded Unit := anyEnvelopeGD bs.length bs

/-- The signed code of one occurrence; a complete value outside `int32` is out of range. -/
def codeGD (n : Nat) : Decoded Int32 :=
  match int32? n with
  | some c => .ok c
  | none => .error .outOfRange

/-- `readStatus` with the `GD-1` scanner, including inside each detail envelope. -/
def readStatusGD : Nat → UStatus → Bytes → Decoded UStatus
  | _, s, [] => .ok s
  | 0, _, _ :: _ => .error .malformed
  | k + 1, s, x :: xs => do
    let (key, rest) ← need (readVar 5 (x :: xs))
    check (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      check (wt == 0)
      let (n, after) ← need (readU64 rest)
      let code ← codeGD n
      readStatusGD k { s with code } after
    else if field = 2 then
      check (wt == 2)
      let (sbs, after) ← need (readBlock rest)
      let text ← need (string? sbs)
      readStatusGD k { s with message := some text } after
    else if field = 3 then
      check (wt == 2)
      let (dbs, after) ← need (readBlock rest)
      anyValidGD dbs
      readStatusGD k { s with details := s.details ++ [dbs] } after
    else
      let after ← skipGD field wt rest
      readStatusGD k s after

/-- `status?` with the `GD-1` scanner. -/
def statusGD (bs : Bytes) : Decoded UStatus := readStatusGD bs.length { code := 0 } bs

/-- Whether a profile result succeeded. -/
def succeeded {α : Type} : Decoded α → Bool
  | .ok _ => true
  | .error _ => false

/-- `statusRepresentable` with `GD-1` detail envelopes. -/
def statusRepresentableGD (s : UStatus) : Bool :=
  s.message.all (fun m => decide (m.toUTF8.size < 2^31)) &&
  s.details.all (fun d => succeeded (anyValidGD d) && decide (d.length < 2^31))

/-- `writeStatus?` with `GD-1` detail envelopes. -/
def writeStatusGD (s : UStatus) : Option Bytes :=
  if statusRepresentableGD s then some (status s) else none

/-! ## Bridges to the frozen decoders -/

/-- A profile result agrees with a frozen `Option` result: success is the frozen success, and
every failure other than `depthExceeded` is a frozen failure. A `depthExceeded` refusal is the
deliberate `GD-1` deviation; the witnesses below show the frozen decoders may then accept. -/
def Agrees {α : Type} : Decoded α → Option α → Prop
  | .ok a, o => o = some a
  | .error e, o => e ≠ .depthExceeded → o = none

theorem agrees_bind {α β : Type} {r : Decoded α} {o : Option α} {k : α → Decoded β}
    {g : α → Option β} (h : Agrees r o) (hk : ∀ a, Agrees (k a) (g a)) :
    Agrees (r >>= k) (o.bind g) := by
  cases r with
  | ok a =>
    simp only [Agrees] at h; subst h
    simpa [bind, Except.bind] using hk a
  | error e =>
    intro hne
    simp only [Agrees] at h
    rw [h hne]; rfl

theorem agrees_none {α : Type} (e : Failure) : Agrees (.error e : Decoded α) none := fun _ => rfl

theorem agrees_depth {α : Type} (o : Option α) : Agrees (.error .depthExceeded : Decoded α) o :=
  fun h => absurd rfl h

theorem agrees_need {α : Type} (o : Option α) : Agrees (need o) o := by
  cases o
  · exact agrees_none _
  · rfl

theorem agrees_check (b : Bool) : Agrees (check b) (guard (b = true)) := by
  cases b
  · exact agrees_none _
  · rfl

theorem agrees_check_decide (p : Prop) [Decidable p] : Agrees (check (decide p)) (guard p) := by
  by_cases h : p
  · simp only [check, h, decide_true, ↓reduceIte, guard]; rfl
  · simp only [check, h, decide_false, Bool.false_eq_true, ↓reduceIte, guard]; exact agrees_none _

theorem skipGD_agrees (field wt : Nat) (xs : Bytes) :
    Agrees (skipGD field wt xs) (skipFieldValue field wt xs) := by
  unfold skipGD
  rw [GD1.skipFieldValue_eq]
  by_cases hc : wt = 3 ∧ GD1.fits xs.length [field] xs = false
  · rw [ite_eq_left hc]; exact agrees_depth _
  · rw [ite_eq_right hc]
    cases skipFieldValue field wt xs with
    | none => exact agrees_none _
    | some r => rfl

theorem anyEnvelopeGD_agrees : ∀ (k : Nat) (bs : Bytes),
    Agrees (anyEnvelopeGD k bs) (guard (anyEnvelope k bs = true))
  | _, [] => by simp [anyEnvelopeGD, anyEnvelope, Agrees, guard]
  | 0, _ :: _ => by simp only [anyEnvelopeGD, anyEnvelope, guard]; exact agrees_none _
  | k + 1, x :: xs => by
    have ih := anyEnvelopeGD_agrees k
    have fail : ∀ e, Agrees (.error e : Decoded Unit) (guard (false = true)) := fun e => by
      simp only [guard, Bool.false_eq_true, ↓reduceIte]; exact agrees_none e
    unfold anyEnvelopeGD anyEnvelope
    cases hv : readVar 5 (x :: xs) with
    | none => exact fail _
    | some p =>
      obtain ⟨key, rest⟩ := p
      simp only [need, bind, Except.bind]
      by_cases hk : keyValid key = true
      · simp only [check, hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        by_cases h1 : key / 8 = 1
        · simp only [h1, ↓reduceIte]
          by_cases hw : (key % 8 == 2) = true
          · simp only [hw, ↓reduceIte, Bool.true_and]
            cases hb : readBlock rest with
            | none => exact fail _
            | some q =>
              obtain ⟨bs, r⟩ := q
              by_cases hs : (string? bs).isSome = true
              · simp only [hs, ↓reduceIte, Bool.true_and]; exact ih r
              · simp only [Bool.not_eq_true] at hs
                simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact fail _
          · simp only [Bool.not_eq_true] at hw
            simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact fail _
        · simp only [h1, ↓reduceIte]
          by_cases h2 : key / 8 = 2
          · simp only [h2, ↓reduceIte]
            by_cases hw : (key % 8 == 2) = true
            · simp only [hw, ↓reduceIte, Bool.true_and]
              cases hb : readBlock rest with
              | none => exact fail _
              | some q => exact ih q.2
            · simp only [Bool.not_eq_true] at hw
              simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact fail _
          · simp only [h2, ↓reduceIte]
            have hs := skipGD_agrees (key / 8) (key % 8) rest
            cases hr : skipGD (key / 8) (key % 8) rest with
            | ok r =>
              rw [hr] at hs
              simp only [Agrees] at hs
              simp only [hs]; exact ih r
            | error e =>
              rw [hr] at hs
              intro hne
              have := hs hne
              simp only [this]; rfl
      · simp only [Bool.not_eq_true] at hk
        simp only [check, hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact fail _

theorem anyValidGD_agrees (bs : Bytes) : Agrees (anyValidGD bs) (guard (anyValid bs = true)) :=
  anyEnvelopeGD_agrees bs.length bs

theorem anyValidGD_ok {bs : Bytes} (h : anyValidGD bs = .ok ()) : anyValid bs = true := by
  have := anyValidGD_agrees bs
  rw [h] at this
  simp only [Agrees] at this
  cases hv : anyValid bs
  · simp [guard, hv] at this
  · rfl

theorem codeGD_agrees (n : Nat) : Agrees (codeGD n) (int32? n) := by
  unfold codeGD
  cases int32? n
  · intro _; rfl
  · rfl

theorem readStatusGD_agrees : ∀ (k : Nat) (s : UStatus) (bs : Bytes),
    Agrees (readStatusGD k s bs) (readStatus k s bs)
  | _, _, [] => by simp [readStatusGD, readStatus, Agrees]
  | 0, _, _ :: _ => by intro _; simp [readStatus]
  | k + 1, s, x :: xs => by
    have ih := readStatusGD_agrees k
    unfold readStatusGD readStatus
    simp only [Option.bind_eq_bind]
    refine agrees_bind (agrees_need _) fun ⟨key, rest⟩ => ?_
    refine agrees_bind (agrees_check _) fun _ => ?_
    by_cases h1 : key / 8 = 1
    · simp only [h1, ↓reduceIte]
      refine agrees_bind (agrees_check_decide _) fun _ => ?_
      refine agrees_bind (agrees_need _) fun ⟨n, after⟩ => ?_
      refine agrees_bind (codeGD_agrees n) fun code => ?_
      exact ih _ _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : key / 8 = 2
      · simp only [h2, ↓reduceIte]
        refine agrees_bind (agrees_check_decide _) fun _ => ?_
        refine agrees_bind (agrees_need _) fun ⟨sbs, after⟩ => ?_
        refine agrees_bind (agrees_need _) fun text => ?_
        exact ih _ _
      · simp only [h2, ↓reduceIte]
        by_cases h3 : key / 8 = 3
        · simp only [h3, ↓reduceIte]
          refine agrees_bind (agrees_check_decide _) fun _ => ?_
          refine agrees_bind (agrees_need _) fun ⟨dbs, after⟩ => ?_
          refine agrees_bind (anyValidGD_agrees dbs) fun _ => ?_
          exact ih _ _
        · simp only [h3, ↓reduceIte]
          refine agrees_bind (skipGD_agrees _ _ _) fun after => ?_
          exact ih _ _

/-- Every profile status decoding agrees with the frozen `status?`. -/
theorem statusGD_agrees (bs : Bytes) : Agrees (statusGD bs) (status? bs) :=
  readStatusGD_agrees bs.length _ bs

theorem writeStatusGD_frozen {s : UStatus} {bs : Bytes} (h : writeStatusGD s = some bs) :
    writeStatus? s = some bs := by
  unfold writeStatusGD at h
  split at h
  · rename_i hr
    unfold statusRepresentableGD at hr
    rw [Bool.and_eq_true] at hr
    have hd : s.details.all (fun d => anyValid d && decide (d.length < 2^31)) = true := by
      have h2 := hr.2
      simp only [List.all_eq_true, Bool.and_eq_true] at h2 ⊢
      intro d hd
      obtain ⟨ha, hl⟩ := h2 d hd
      refine ⟨anyValidGD_ok ?_, hl⟩
      unfold succeeded at ha
      split at ha
      · rename_i u hu; cases u; exact hu
      · cases ha
    unfold writeStatus? statusRepresentable
    rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hr.1, hd⟩)]
    exact h
  · cases h

/-! ## The bound is exact inside a status -/

instance decEqDecoded {α : Type} [DecidableEq α] : DecidableEq (Decoded α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- A status with one unknown field-5 group holding `n` nested groups (`GD1.nested`). -/
def nestedStatus (n : Nat) : Bytes := 43 :: GD1.nested n

private theorem readVar5_43 (rest : Bytes) : readVar 5 (43 :: rest) = some (43, rest) := rfl

private theorem keyValid_43 : keyValid 43 = true := by decide

/-- Depth 64 inside a status is skipped. -/
theorem status_depth64_accepted : statusGD (nestedStatus 63) = .ok { code := 0 } := by
  unfold statusGD nestedStatus
  rw [show (43 :: GD1.nested 63).length = (GD1.nested 63).length + 1 from rfl, readStatusGD]
  simp only [need, readVar5_43, check, keyValid_43, skipGD, bind, Except.bind, ↓reduceIte,
    show 43 / 8 = 5 by decide, show 43 % 8 = 3 by decide,
    show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide, show ¬ (5 = 3) by decide,
    GD1.depth64_accepted]
  rw [readStatusGD]

/-- Depth 65 inside a status is refused. -/
theorem status_depth65_refused : statusGD (nestedStatus 64) = .error .depthExceeded := by
  unfold statusGD nestedStatus
  rw [show (43 :: GD1.nested 64).length = (GD1.nested 64).length + 1 from rfl, readStatusGD]
  simp only [need, readVar5_43, check, keyValid_43, skipGD, bind, Except.bind, ↓reduceIte,
    show 43 / 8 = 5 by decide, show 43 % 8 = 3 by decide,
    show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide, show ¬ (5 = 3) by decide,
    GD1.depth65_refused]

/-- The frozen decoder accepts depth 65. -/
theorem status_depth65_frozen_accepts : status? (nestedStatus 64) = some { code := 0 } := by
  unfold status? nestedStatus
  rw [show (43 :: GD1.nested 64).length = (GD1.nested 64).length + 1 from rfl, readStatus]
  simp only [readVar5_43, keyValid_43, Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def,
    ↓reduceIte, show 43 / 8 = 5 by decide, show 43 % 8 = 3 by decide,
    show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide, show ¬ (5 = 3) by decide,
    GD1.depth65_frozen_accepts]
  rw [readStatus]

end UpWireProtobufCore.Messages
