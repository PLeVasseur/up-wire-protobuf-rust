-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.StatusDecode
import UpWireProtobufCore.UpCore

/-!
# What a decoded status view returns

A `DecodedStatus` holds its input, so every accessor is stated for the one status `s` that the view
represents (`ViewRel`). `next_detail` reads one detail from a field boundary (`CursorRel`): starting
at offset zero and following the returned offsets yields exactly the details of `s` in order, in one
pass (`details_all`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Basics.Proto
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

theorem statusfields_clone_spec (x : status.StatusFields) :
    status.StatusFields.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [status.StatusFields.Insts.CoreCloneClone.clone]

theorem decodedstatus_clone_spec (x : status.DecodedStatus) :
    status.DecodedStatus.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [status.DecodedStatus.Insts.CoreCloneClone.clone]

/-- `DecodedStatus::code` is the code of the represented status. -/
theorem view_code_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.code v ⦃ c => absCode c = s.code ⦄ := by
  have := h.fields.code
  simpa [status.DecodedStatus.impl.code, up_core.status.UStatusCode.impl.from_raw, absCode, absI32]
    using this

theorem view_detail_count_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.detail_count v ⦃ n => n.val = s.details.length ⦄ := by
  simpa [status.DecodedStatus.impl.detail_count] using h.fields.count

/-- `DecodedStatus::message_bytes` is the UTF-8 encoding of the represented message. -/
theorem view_message_bytes_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.message_bytes v ⦃ o =>
      o.map absBytes = s.message.map (fun t => t.toUTF8.toList) ⦄ := by
  unfold status.DecodedStatus.impl.message_bytes
  have hm := h.fields.message; have hb := h.fields.message_bounds
  cases hsp : v.fields.message_span with
  | none => rw [hsp] at hm; cases hs : s.message <;> simp_all
  | some p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨hp1, hp2⟩ := hb (f, t) hsp
    rw [hsp] at hm
    simp only at hp1 hp2 ⊢
    apply WP.spec_mono (byte_span_spec v.input f t)
    intro o ho
    rw [ho]
    simp only [hp1, hp2, and_self, ↓reduceIte]
    cases hs : s.message with
    | none => rw [hs] at hm; simp at hm
    | some t =>
      rw [hs] at hm; simp only [Option.map_some, Option.some.injEq] at hm
      simp only [Option.map_some, Option.some.injEq]
      exact (string?_toUTF8 hm).symm

/-! ## The detail cursor -/

/-- A field other than a detail is skipped to the same place by the unknown-field scanner, and it
leaves the details alone. -/
theorem statusStep_skip {s s' : UStatus} {f wt : Nat} {rest after : Bytes} (hf : f ≠ 3)
    (h : statusStep s f wt rest = .ok (s', after)) :
    skipGD f wt rest = .ok after ∧ s'.details = s.details := by
  unfold statusStep at h
  by_cases h1 : f = 1
  · simp only [h1, ↓reduceIte] at h
    by_cases hw : wt = 0
    · subst hw
      cases hu : readU64 rest with
      | none => simp [hu, check, need, Bind.bind, Except.bind] at h
      | some q =>
        cases hc : codeGD q.1 with
        | error e => simp [hu, hc, check, need, Bind.bind, Except.bind] at h
        | ok c =>
          simp only [hu, hc, check, need, Bind.bind, Except.bind, Pure.pure, Except.pure,
            beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp [skipGD, GD1.skipFieldValue, hu], rfl⟩
    · simp [hw, check, Bind.bind, Except.bind] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : f = 2
    · simp only [h2, ↓reduceIte] at h
      by_cases hw : wt = 2
      · subst hw
        cases hb : readBlock rest with
        | none => simp [hb, blockStep, need, Bind.bind, Except.bind] at h
        | some q =>
          cases hs : string? q.1 with
          | none => simp [hb, hs, blockStep, need, Bind.bind, Except.bind] at h
          | some text =>
            simp only [hb, hs, blockStep, need, Bind.bind, Except.bind, Pure.pure, Except.pure,
              ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by simp [skipGD, GD1.skipFieldValue, hb], rfl⟩
      · simp [hw, blockStep, Bind.bind, Except.bind] at h
    · simp only [h2, hf, ↓reduceIte] at h
      cases hs : skipGD f wt rest with
      | error e => simp [hs, Bind.bind, Except.bind] at h
      | ok r =>
        simp only [hs, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩

/-- A detail step appends its body. -/
theorem statusStep_detail {s s' : UStatus} {wt : Nat} {rest after : Bytes}
    (h : statusStep s 3 wt rest = .ok (s', after)) :
    ∃ d, blockStep wt rest = .ok (d, after) ∧ s'.details = s.details ++ [d] := by
  unfold statusStep at h
  simp only [show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide, ↓reduceIte] at h
  cases hb : blockStep wt rest with
  | error e => simp [hb, Bind.bind, Except.bind] at h
  | ok q =>
    cases ha : anyValidGD q.1 with
    | error e => simp [hb, ha, Bind.bind, Except.bind] at h
    | ok u =>
      simp only [hb, ha, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨q.1, rfl, rfl⟩

/-- Reading on only appends details. -/
theorem readStatusGD_prefix : ∀ (F : Nat) (s s' : UStatus) (L : Bytes),
    readStatusGD F s L = .ok s' → s.details <+: s'.details
  | F, s, s', [], h => by
    have : s = s' := by cases F <;> simpa [readStatusGD] using h
    rw [this]
  | 0, s, s', x :: xs, h => by simp [readStatusGD] at h
  | F + 1, s, s', x :: xs, h => by
    rw [readStatusGD_step] at h
    unfold keyStep at h
    split at h
    · cases h
    · rename_i key rest _
      cases hs : statusStep s (key / 8) (key % 8) rest with
      | error e => simp [hs, Bind.bind, Except.bind] at h
      | ok q =>
        obtain ⟨s1, after⟩ := q
        simp only [hs, Bind.bind, Except.bind] at h
        have ih := readStatusGD_prefix F s1 s' after h
        by_cases h3 : key / 8 = 3
        · rw [h3] at hs
          obtain ⟨d, _, hd⟩ := statusStep_detail hs
          rw [hd] at ih
          exact (List.prefix_append _ _).trans ih
        · rw [← (statusStep_skip h3 hs).2]; exact ih

/-- What `find_detail` returns when the rest of the input decodes from `s1` to `s`: no detail left,
or the next detail's range, after which the rest decodes from a status with that detail appended. -/
def FindOut (bs : Slice U8) (offset : Nat) (s1 s : UStatus) : Option (Usize × Usize) → Prop
  | none => s.details = s1.details
  | some (f, t) => f.val ≤ t.val ∧ t.val ≤ bs.length ∧ offset < t.val ∧
      ∃ F s2, bs.length - t.val ≤ F ∧ readStatusGD F s2 ((absBytes bs).drop t.val) = .ok s ∧
        s2.details = s1.details ++ [absRange bs f.val t.val]

theorem find_detail_loop_unfold (bs : Slice U8) (offset : Usize) :
    status.find_detail_loop bs offset =
      (do let r ← status.find_detail_loop.body bs offset
          match r with
          | ControlFlow.cont o => status.find_detail_loop bs o
          | ControlFlow.done x => ok x) := by
  rw [status.find_detail_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with o | x <;> rfl

theorem find_detail_loop_spec (bs : Slice U8) (s : UStatus) :
    ∀ (t : Nat) (offset : Usize) (F : Nat) (s1 : UStatus),
      bs.length - offset.val = t → offset.val ≤ bs.length → bs.length - offset.val ≤ F →
      readStatusGD F s1 ((absBytes bs).drop offset.val) = .ok s →
      status.find_detail_loop bs offset ⦃ r => FindOut bs offset.val s1 s r ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro offset F s1 ht hle hF hdec
  rw [find_detail_loop_unfold]
  unfold status.find_detail_loop.body
  rw [get_from bs offset hle]
  simp only [bind_ok]
  step with read_tag_spec as ⟨o, ho, hb⟩
  rw [absBytes_drop] at ho
  by_cases he : offset.val = bs.length
  · have hnil : (absBytes bs).drop offset.val = [] := by
      rw [List.drop_eq_nil_iff, absBytes_length]; omega
    rw [hnil] at ho hdec
    have hs : s1 = s := by cases F <;> simpa [readStatusGD] using hdec
    cases o with
    | none => simp [FindOut, hs]
    | some p =>
      obtain ⟨_, _, _, _, h0, h1⟩ := hb p rfl
      rw [slice_drop_length] at h1; omega
  · obtain ⟨x, xs, hcons⟩ := drop_cons_of_lt (L := absBytes bs) (n := offset.val)
      (by rw [absBytes_length]; omega)
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hcons, readStatusGD_step, ← hcons] at hdec
    cases o with
    | none =>
      rw [keyStep_none _ (by rw [← ho]; rfl)] at hdec
      cases hdec
    | some p =>
      obtain ⟨tg, kl⟩ := p
      obtain ⟨hk8, hf1, hfmax, _, hkl0, hkll⟩ := hb (tg, kl) rfl
      simp only at hk8 hf1 hfmax hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some] at ho
      rw [keyStep_some _ ho.symm] at hdec
      obtain ⟨hdiv, hmod⟩ := key_parts tg hk8
      rw [hdiv, hmod, List.drop_drop] at hdec
      have hst : (core.num.Usize.wrapping_add offset kl).val = offset.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      cases hss : statusStep s1 tg.field_num.val tg.kind.val
          (List.drop (offset.val + kl.val) (absBytes bs)) with
      | error e => simp [hss, Bind.bind, Except.bind] at hdec
      | ok q =>
        obtain ⟨s2, after⟩ := q
        simp only [hss, Bind.bind, Except.bind] at hdec
        simp only [uncurry_apply_pair, lift, bind_ok, tag.WireTag.impl.field_number,
          tag.WireTag.impl.wire_type]
        by_cases h3 : tg.field_num.val = 3
        · have h3' : tg.field_num = 3#u32 := by scalar_tac
          simp only [h3', ↓reduceIte]
          rw [h3] at hss
          obtain ⟨d, hd, hds⟩ := statusStep_detail hss
          step with read_block_spec as ⟨r, hr, hrb⟩
          rw [hst, hd] at hr
          cases r with
          | Err e => simp [blockOut] at hr
          | Ok p =>
            obtain ⟨f, t'⟩ := p
            obtain ⟨hsf, hft, ht'⟩ := hrb f t' rfl
            rw [hst] at hsf
            simp only [blockOut, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            simp only [bind_ok, WP.spec_ok, FindOut]
            exact ⟨hft, ht', by omega, F', s2, by omega, hdec, hds⟩
        · have h3' : ¬ tg.field_num = 3#u32 := by scalar_tac
          simp only [h3', ↓reduceIte]
          obtain ⟨hskip, hds⟩ := statusStep_skip h3 hss
          step with skip_unknown_out_spec as ⟨r, hr, hrb⟩
          rw [hst, hskip] at hr
          cases r with
          | Err e => simp [endOut] at hr
          | Ok t' =>
            obtain ⟨hst', ht'⟩ := hrb t' rfl
            rw [hst] at hst'
            simp only [endOut, Except.ok.injEq] at hr
            subst hr
            simp only [bind_ok]
            have := ih (bs.length - t'.val) (by omega) t' F' s2 rfl ht' (by omega) hdec
            apply WP.spec_mono this
            intro r hr
            cases r with
            | none => simpa [FindOut, hds] using hr
            | some p =>
              obtain ⟨f, t2⟩ := p
              simp only [FindOut, hds] at hr ⊢
              obtain ⟨h1, h2, h4, h5⟩ := hr
              exact ⟨h1, h2, by omega, h5⟩

/-- `offset` is a field boundary of the input `bs` of a view of `s`, just after its first `k`
details. -/
def CursorRel (bs : Slice U8) (s : UStatus) (k offset : Nat) : Prop :=
  offset ≤ bs.length ∧ k ≤ s.details.length ∧
    ∃ F s1, bs.length - offset ≤ F ∧ readStatusGD F s1 ((absBytes bs).drop offset) = .ok s ∧
      s1.details = s.details.take k

theorem cursor_start {v : status.DecodedStatus} {s : UStatus} (h : ViewRel v s) :
    CursorRel v.input s 0 0 :=
  ⟨by simp, by simp, v.input.length, { code := 0 }, by simp,
    by simpa [statusGD] using h.decoded, by simp⟩

theorem find_detail_spec (bs : Slice U8) (offset : Usize) (s : UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    status.find_detail bs offset ⦃ r =>
      match r with
      | none => k = s.details.length
      | some (f, t) => f.val ≤ t.val ∧ t.val ≤ bs.length ∧ offset.val < t.val ∧
          s.details[k]? = some (absRange bs f.val t.val) ∧ CursorRel bs s (k + 1) t.val ⦄ := by
  obtain ⟨hle, hk, F, s1, hF, hdec, hd⟩ := h
  unfold status.find_detail
  apply WP.spec_mono (find_detail_loop_spec bs s _ offset F s1 rfl hle hF hdec)
  intro r hr
  cases r with
  | none =>
    simp only [FindOut, hd] at hr
    have := congrArg List.length hr
    simp at this; omega
  | some p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨h1, h2, h3, F', s2, hF', hdec', hd'⟩ := hr
    obtain ⟨ys, hys⟩ := readStatusGD_prefix F' s2 s _ hdec'
    rw [hd', hd] at hys
    have hlen : (s.details.take k).length = k := by simp; omega
    have hget : s.details[k]? = some (absRange bs f.val t.val) := by
      rw [← hys, List.append_assoc, List.getElem?_append_right (by omega), hlen]; simp
    have hkl : k < s.details.length := (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨h1, h2, h3, hget, h2, hkl, F', s2, hF', hdec', ?_⟩
    rw [hd', hd, List.take_add_one, hget]; rfl

/-- `next_detail` from the boundary after `k` details: the detail at index `k` and the boundary
after it, or nothing exactly when all details were read. -/
theorem next_detail_spec (bs : Slice U8) (offset : Usize) (s : UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    status.next_detail bs offset ⦃ r =>
      match r with
      | none => k = s.details.length
      | some (d, t) => s.details[k]? = some (absBytes d) ∧ offset.val < t.val ∧
          CursorRel bs s (k + 1) t.val ⦄ := by
  unfold status.next_detail
  step with find_detail_spec bs offset s k h as ⟨r, hr⟩
  cases r with
  | none => simpa using hr
  | some p =>
    obtain ⟨f, t⟩ := p
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    simp only
    step with byte_span_spec as ⟨o, ho⟩
    simp only [h1, h2, and_self, ↓reduceIte] at ho
    cases o with
    | none => simp at ho
    | some d =>
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [WP.spec_ok]
      exact ⟨by rw [h4, ho], h3, h5⟩

/-- `DecodedStatus::details` starts at the first field and counts every detail. -/
theorem view_details_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.details v ⦃ d => d.input = v.input ∧
      CursorRel d.input s 0 d.offset.val ∧ d.remaining.val = s.details.length ⦄ := by
  unfold status.DecodedStatus.impl.details
  simp only [WP.spec_ok]
  exact ⟨trivial, by simpa using cursor_start h, h.fields.count⟩

/-- A hand transcription of the Rust detail iterator (`cfg(not(charon))`): stop when `remaining`
is zero, otherwise take `next_detail` and continue at the returned offset. -/
def collectDetails (bs : Slice U8) : Nat → Usize → Result (List (Slice U8))
  | 0, _ => ok []
  | remaining + 1, offset => do
    let r ← status.next_detail bs offset
    match r with
    | none => ok []
    | some (d, stop) => do
      let ds ← collectDetails bs remaining stop
      ok (d :: ds)

theorem collectDetails_spec (bs : Slice U8) (s : UStatus) :
    ∀ (n k : Nat) (offset : Usize), CursorRel bs s k offset.val → k + n = s.details.length →
      collectDetails bs n offset ⦃ ds => ds.map absBytes = s.details.drop k ⦄
  | 0, k, offset, _, hn => by simp [collectDetails, show s.details.length ≤ k by omega]
  | n + 1, k, offset, h, hn => by
    unfold collectDetails
    step with next_detail_spec bs offset s k h as ⟨r, hr⟩
    cases r with
    | none => simp only at hr; omega
    | some p =>
      obtain ⟨d, t⟩ := p
      obtain ⟨h1, _, h3⟩ := hr
      simp only
      step with collectDetails_spec bs s n (k + 1) t h3 (by omega) as ⟨ds, hds⟩
      rw [List.map_cons, hds]
      obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp h1
      rw [List.drop_eq_getElem_cons hk, hg]

/-- Iterating over a view yields exactly the details of the represented status, in order. -/
theorem details_all (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    (do let d ← status.DecodedStatus.impl.details v
        collectDetails d.input d.remaining.val d.offset) ⦃ ds => ds.map absBytes = s.details ⦄ := by
  step with view_details_spec v s h as ⟨d, hin, hc, hn⟩
  have := collectDetails_spec d.input s d.remaining.val 0 d.offset hc (by omega)
  simpa using this

end UpWireProtobufCore
