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
open UPProtocol.Basics UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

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

/-- `DecodedStatus::message` decodes the validated UTF-8 message bytes without failure. -/
theorem view_message_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.message v ⦃ o =>
      o.map absBytes = s.message.map (fun t => t.toUTF8.toList) ⦄ := by
  unfold status.DecodedStatus.impl.message
  step with view_message_bytes_spec v s h as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; exact ho
  | some utf8 =>
    cases hm : s.message with
    | none => rw [hm] at ho; simp at ho
    | some text =>
      rw [hm] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [core.str.converts.from_utf8]
      have hba : (⟨(utf8.val.map fun b => UInt8.ofNat b.val).toArray⟩ : ByteArray) =
          toByteArray text.toUTF8.toList := by
        change toByteArray (absBytes utf8) = toByteArray text.toUTF8.toList
        rw [ho]
      rw [hba, fromUTF8?_toUTF8_toList]
      simp only [bind_ok, WP.spec_ok]
      exact congrArg some ho

/-- `DecodedStatus::details` starts at the first field and counts every detail. -/
theorem view_details_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    status.DecodedStatus.impl.details v ⦃ d => d.input = v.input ∧
      CursorRel d.input s 0 d.offset.val ∧ d.remaining.val = s.details.length ⦄ := by
  unfold status.DecodedStatus.impl.details
  simp only [WP.spec_ok]
  exact ⟨trivial, by simpa using cursor_start h, h.fields.count⟩

theorem statusdetails_clone_spec (d : status.StatusDetails) :
    status.StatusDetails.Insts.CoreCloneClone.clone d ⦃ r => r = d ⦄ := by
  simp [status.StatusDetails.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone,
    core.clone.impls.CloneUsize.clone, lift]

theorem statusdetails_remaining_spec (d : status.StatusDetails) :
    status.StatusDetails.impl.remaining d ⦃ n => n = d.remaining ⦄ := by
  simp [status.StatusDetails.impl.remaining]

theorem statusdetails_size_hint_bounds_spec (d : status.StatusDetails) :
    status.StatusDetails.impl.size_hint_bounds d ⦃ p => p = (d.remaining, some d.remaining) ⦄ := by
  simp [status.StatusDetails.impl.size_hint_bounds]

/-- One step of the extracted `StatusDetails::next_item` iterator cursor. -/
theorem statusdetails_next_item_spec (d : status.StatusDetails) (s : UStatus) (k : Nat)
    (hc : CursorRel d.input s k d.offset.val) (hn : k + d.remaining.val = s.details.length) :
    status.StatusDetails.impl.next_item d ⦃ r =>
      match r.1 with
      | none => k = s.details.length ∧ r.2 = d
      | some item => s.details[k]? = some (absBytes item) ∧
          r.2.input = d.input ∧ CursorRel r.2.input s (k + 1) r.2.offset.val ∧
          r.2.remaining.val = d.remaining.val - 1 ⦄ := by
  unfold status.StatusDetails.impl.next_item
  by_cases hz : d.remaining = 0#usize
  · have hzv : d.remaining.val = 0 := by rw [hz]; rfl
    simp only [hz, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, trivial⟩
  · have hzv : 0 < d.remaining.val := by
      have : d.remaining.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      omega
    simp only [hz, ↓reduceIte]
    step with next_detail_spec d.input d.offset s k hc as ⟨o, ho⟩
    cases o with
    | none => simp only at ho; omega
    | some p =>
      obtain ⟨detail, stop⟩ := p
      obtain ⟨hget, _, hcur⟩ := ho
      have hw : (core.num.Usize.wrapping_sub d.remaining 1#usize).val = d.remaining.val - 1 :=
        wrapping_sub_usize_val d.remaining 1#usize (by simp; omega)
      simp only [lift, bind_ok]
      change ok (some detail, { d with offset := stop, remaining := core.num.Usize.wrapping_sub d.remaining 1#usize }) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨hget, rfl, hcur, hw⟩

/-- Drain `n` items by repeatedly calling the extracted `StatusDetails::next_item`. -/
def drainDetails : Nat → status.StatusDetails → Result (List (Slice U8))
  | 0, _ => ok []
  | n + 1, d => do
    let (item, d') ← status.StatusDetails.impl.next_item d
    match item with
    | none => ok []
    | some x => do
      let xs ← drainDetails n d'
      ok (x :: xs)

theorem drainDetails_spec (s : UStatus) :
    ∀ (n k : Nat) (d : status.StatusDetails),
      CursorRel d.input s k d.offset.val → k + n = s.details.length → d.remaining.val = n →
      drainDetails n d ⦃ ds => ds.map absBytes = s.details.drop k ⦄
  | 0, k, d, _, hn, _ => by simp [drainDetails, show s.details.length ≤ k by omega]
  | n + 1, k, d, hc, hn, hrem => by
    unfold drainDetails
    step with statusdetails_next_item_spec d s k hc (by omega) as ⟨item, d', hstep⟩
    cases item with
    | none => simp only at hstep; omega
    | some x =>
      obtain ⟨hget, _, hcur, hrem'⟩ := hstep
      simp only
      step with drainDetails_spec s n (k + 1) d' hcur (by omega) (by omega) as ⟨xs, hxs⟩
      rw [List.map_cons, hxs]
      obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp hget
      rw [List.drop_eq_getElem_cons hk, hg]

/-- Repeatedly calling the extracted `StatusDetails::next_item` from `DecodedStatus::details`
yields all details of the represented status in message order. -/
theorem details_all (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    (do let d ← status.DecodedStatus.impl.details v
        drainDetails d.remaining.val d) ⦃ ds => ds.map absBytes = s.details ⦄ := by
  step with view_details_spec v s h as ⟨d, _, hc, hn⟩
  have := drainDetails_spec s d.remaining.val 0 d hc (by omega) rfl
  simpa using this

/-! ## `fill_slots` and `DecodedStatus::to_status` -/

theorem fill_slots_loop_unfold (bs : Slice U8) (slots : Slice (Slice U8)) (count idx off : Usize) :
    status.fill_slots_loop
      SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8
      bs slots count idx off =
      (do let r ← status.fill_slots_loop.body
            SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8
            bs count slots idx off
          match r with
          | ControlFlow.cont (sl, i, o) =>
            status.fill_slots_loop
              SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8
              bs sl count i o
          | ControlFlow.done x => ok x) := by
  rw [status.fill_slots_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨sl, i, o⟩ | x <;> rfl

theorem fill_slots_loop_spec (bs : Slice U8) (s : UStatus) (count : Usize)
    (hcnt : count.val = s.details.length) :
    ∀ (t : Nat) (slots : Slice (Slice U8)) (idx off : Usize),
      count.val - idx.val = t → idx.val ≤ count.val → count.val ≤ slots.length →
      CursorRel bs s idx.val off.val →
      (slots.val.take idx.val).map absBytes = s.details.take idx.val →
      status.fill_slots_loop
        SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8
        bs slots count idx off ⦃ r =>
          r.1 = true ∧ r.2.length = slots.length ∧
          (r.2.val.take count.val).map absBytes = s.details ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro slots idx off ht hle hsl hcur hpre
  rw [fill_slots_loop_unfold]
  unfold status.fill_slots_loop.body
  by_cases hlt : idx < count
  · have hltv : idx.val < count.val := by scalar_tac
    simp only [hlt, ↓reduceIte,
      SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8,
      SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8.next_at]
    step with next_detail_spec bs off s idx.val hcur as ⟨o, ho⟩
    cases o with
    | none => simp only at ho; omega
    | some p =>
      obtain ⟨item, stop⟩ := p
      obtain ⟨hget, _, hcur'⟩ := ho
      simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok,
        Slice.getElem?_Usize_eq]
      have hidx_lt : idx.val < slots.val.length := by simp only [Slice.length] at hsl; omega
      rw [List.getElem?_eq_getElem hidx_lt]
      simp only [lift, bind_ok, uncurry_apply_pair]
      have hw : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_wadd _ _ (by have := slice_len_le_max slots; simp; omega)
      set slots1 := slots.set_opt idx (some item) with hslots1
      have hsl1 : slots1.length = slots.length := by simp [hslots1, Slice.length]
      have htake1 : (slots1.val.take (idx.val + 1)).map absBytes = s.details.take (idx.val + 1) := by
        simp only [hslots1, Slice.set_opt_val_eq, set_opt_some]
        have hli : idx.val < (slots.val.set idx.val item).length := by simpa using hidx_lt
        rw [List.take_succ_eq_append_getElem hli, List.getElem_set_self,
          List.take_set_of_le (le_refl _), List.map_append, hpre, List.take_add_one, hget]
        simp
      have hrec := ih (count.val - (idx.val + 1)) (by omega) slots1
        (core.num.Usize.wrapping_add idx 1#usize) stop (by rw [hw]) (by rw [hw]; omega)
        (by rw [hsl1]; exact hsl) (by rw [hw]; exact hcur') (by rw [hw]; exact htake1)
      apply WP.spec_mono hrec
      intro r hr
      exact ⟨hr.1, by rw [hr.2.1, hsl1], hr.2.2⟩
  · have heq : idx.val = count.val := by scalar_tac
    simp only [hlt, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨trivial, trivial, ?_⟩
    rw [← heq, hpre, heq, hcnt, List.take_length]

/-- `DecodedStatus::to_status` fills the front of `slots` with all details when enough slots
are provided, or returns `none` leaving `slots` unchanged when `slots` is too short. -/
theorem view_to_status_spec (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s)
    (slots : Slice (Slice U8)) :
    status.DecodedStatus.impl.to_status v slots ⦃ r =>
      if s.details.length ≤ slots.length then
        ∃ u, r.1 = some u ∧ absCode u.status_code = s.code ∧
          u.developer_message.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
          u.detail_payloads.val.map absBytes = s.details ∧
          r.2.length = slots.length
      else r.1 = none ∧ r.2 = slots ⦄ := by
  unfold status.DecodedStatus.impl.to_status
  step with view_detail_count_spec v s h as ⟨count, hcnt⟩
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  by_cases hfit : s.details.length ≤ slots.length
  · have hle : count.val ≤ slots.val.length := by simp only [Slice.length] at hfit; omega
    simp only [hfit, ↓reduceIte, hle]
    set filled : Slice (Slice U8) :=
      Slice.from (slots.val.slice 0 count.val) (by scalar_tac) with hfilled
    have hflen : filled.length = count.val := by
      simp [hfilled, Slice.length, List.slice]; omega
    unfold status.fill_slots
    have hfill := fill_slots_loop_spec v.input s count hcnt count.val filled 0#usize 0#usize
      (by simp) (by simp) (by rw [hflen]) (by simpa using cursor_start h) (by simp)
    step with hfill as ⟨b, filled1, hb, hlen1, htake1⟩
    simp only [hb, ↓reduceIte]
    step with view_code_spec v s h as ⟨uc, huc⟩
    step with view_message_spec v s h as ⟨om, hom⟩
    step with ustatus_with_details_spec uc om filled1 as ⟨u, huc', hom', hdet'⟩
    refine ⟨u, rfl, by rw [huc', huc], by rw [hom', hom], ?_, ?_⟩
    · rw [hdet']
      have htake_all : filled1.val.take count.val = filled1.val := by
        apply List.take_of_length_le
        have : filled1.val.length = count.val := by simpa [Slice.length] using hlen1.trans hflen
        omega
      rwa [htake_all] at htake1
    · have hfl : filled1.val.length = count.val := by simpa [Slice.length] using hlen1.trans hflen
      simp only [hfl, ↓reduceDIte, Slice.length, Slice.from_val, List.length_setSlice!]
  · have hgt : ¬ count.val ≤ slots.val.length := by simp only [Slice.length] at hfit; omega
    simp [hfit, hgt]

/-! ## Value equality (`DecodedStatus::eq`) -/

theorem opt_bytes_eq_spec (a b : Option (Slice U8)) :
    status.opt_bytes_eq a b ⦃ r => r = decide (a.map absBytes = b.map absBytes) ⦄ := by
  unfold status.opt_bytes_eq
  cases a with
  | none =>
    cases b <;> simp
  | some x =>
    cases b with
    | none => simp
    | some y => simpa using bytes_eq_spec x y

theorem details_iter_eq_loop_unfold (left right : Slice U8) (rem lo ro : Usize) (eq : Bool) :
    status.details_iter_eq_loop left right rem lo ro eq =
      (do let r ← status.details_iter_eq_loop.body left right rem lo ro eq
          match r with
          | ControlFlow.cont (r', l', ro', e') =>
            status.details_iter_eq_loop left right r' l' ro' e'
          | ControlFlow.done b => ok b) := by
  rw [status.details_iter_eq_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨r', l', ro', e'⟩ | b <;> rfl

theorem details_iter_eq_loop_false (left right : Slice U8) (rem lo ro : Usize) :
    status.details_iter_eq_loop left right rem lo ro false ⦃ b => b = false ⦄ := by
  rw [details_iter_eq_loop_unfold]
  unfold status.details_iter_eq_loop.body
  by_cases h : rem > 0#usize <;> simp [h]

theorem details_iter_eq_loop_spec (left right : Slice U8) (s1 s2 : UStatus)
    (hlen : s1.details.length = s2.details.length) :
    ∀ (n k : Nat) (rem lo ro : Usize),
      rem.val = n → k + n = s1.details.length →
      CursorRel left s1 k lo.val → CursorRel right s2 k ro.val →
      status.details_iter_eq_loop left right rem lo ro true ⦃ b =>
        b = decide (s1.details.drop k = s2.details.drop k) ⦄
  | 0, k, rem, lo, ro, hrem, hkn, _, _ => by
    rw [details_iter_eq_loop_unfold]
    unfold status.details_iter_eq_loop.body
    have hng : ¬ rem > 0#usize := by scalar_tac
    have hd1 : s1.details.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hd2 : s2.details.drop k = [] := List.drop_eq_nil_of_le (by omega)
    simp [hng, hd1, hd2]
  | n + 1, k, rem, lo, ro, hrem, hkn, hc1, hc2 => by
    rw [details_iter_eq_loop_unfold]
    unfold status.details_iter_eq_loop.body
    have hgt : rem > 0#usize := by scalar_tac
    simp only [hgt, ↓reduceIte]
    step with next_detail_spec left lo s1 k hc1 as ⟨o1, ho1⟩
    step with next_detail_spec right ro s2 k hc2 as ⟨o2, ho2⟩
    cases o1 with
    | none => simp only at ho1; omega
    | some p1 =>
      obtain ⟨a, nl⟩ := p1
      obtain ⟨hg1, _, hc1'⟩ := ho1
      cases o2 with
      | none => simp only at ho2; omega
      | some p2 =>
        obtain ⟨b, nr⟩ := p2
        obtain ⟨hg2, _, hc2'⟩ := ho2
        obtain ⟨hk1, h1⟩ := List.getElem?_eq_some_iff.mp hg1
        obtain ⟨hk2, h2⟩ := List.getElem?_eq_some_iff.mp hg2
        rw [List.drop_eq_getElem_cons hk1, List.drop_eq_getElem_cons hk2, h1, h2]
        step with bytes_eq_spec a b as ⟨beq, hbeq⟩
        by_cases hab : absBytes a = absBytes b
        · have hbt : beq = true := by rw [hbeq, hab]; simp
          simp only [hbt, ↓reduceIte, lift, bind_ok, List.cons.injEq, hab, true_and]
          have hw : (core.num.Usize.wrapping_sub rem 1#usize).val = n := by
            have := wrapping_sub_usize_val rem 1#usize (by simp; omega)
            have h1u : (1#usize).val = 1 := rfl
            omega
          exact details_iter_eq_loop_spec left right s1 s2 hlen n (k + 1)
            (core.num.Usize.wrapping_sub rem 1#usize) nl nr hw (by omega) hc1' hc2'
        · have hbf : beq = false := by rw [hbeq]; simp [hab]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.cons.injEq, hab, false_and,
            decide_false]
          exact details_iter_eq_loop_false left right rem lo ro

theorem details_iter_eq_spec (v1 v2 : status.DecodedStatus) (s1 s2 : UStatus)
    (h1 : ViewRel v1 s1) (h2 : ViewRel v2 s2) (count : Usize)
    (hc1 : count.val = s1.details.length) (hc2 : count.val = s2.details.length) :
    status.details_iter_eq v1.input v2.input count ⦃ b => b = decide (s1.details = s2.details) ⦄ := by
  unfold status.details_iter_eq
  have h := details_iter_eq_loop_spec v1.input v2.input s1 s2 (by omega) count.val 0 count
    0#usize 0#usize rfl (by omega) (by simpa using cursor_start h1) (by simpa using cursor_start h2)
  simpa using h

/-- `DecodedStatus::eq` decides semantic `UStatus` equality regardless of wire encoding. -/
theorem view_eq_spec (v1 v2 : status.DecodedStatus) (s1 s2 : UStatus)
    (h1 : ViewRel v1 s1) (h2 : ViewRel v2 s2) :
    status.DecodedStatus.Insts.CoreCmpPartialEqDecodedStatus.eq v1 v2 ⦃ b =>
      b = decide (s1 = s2) ⦄ := by
  unfold status.DecodedStatus.Insts.CoreCmpPartialEqDecodedStatus.eq
  step with view_code_spec v1 s1 h1 as ⟨c1, hc1⟩
  step with view_code_spec v2 s2 h2 as ⟨c2, hc2⟩
  step with ustatuscode_eq_spec c1 c2 as ⟨bceq, hbceq⟩
  have hcode_iff : c1.raw = c2.raw ↔ s1.code = s2.code := by
    rw [← hc1, ← hc2]
    constructor
    · intro h; simp [absCode, h]
    · intro h
      have hi := congrArg Int32.toInt h
      have hi1 : (absCode c1).toInt = c1.raw.val := by
        unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
      have hi2 : (absCode c2).toInt = c2.raw.val := by
        unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
      rw [hi1, hi2] at hi
      exact IScalar.eq_of_val_eq hi
  by_cases hceq : s1.code = s2.code
  · have hct : bceq = true := by rw [hbceq, decide_eq_true_eq]; exact hcode_iff.mpr hceq
    simp only [hct, ↓reduceIte]
    step with view_detail_count_spec v1 s1 h1 as ⟨n1, hn1⟩
    step with view_detail_count_spec v2 s2 h2 as ⟨n2, hn2⟩
    by_cases hneq : n1 = n2
    · simp only [hneq, ↓reduceIte]
      step with view_message_bytes_spec v1 s1 h1 as ⟨m1, hm1⟩
      step with view_message_bytes_spec v2 s2 h2 as ⟨m2, hm2⟩
      step with opt_bytes_eq_spec m1 m2 as ⟨bmeq, hbmeq⟩
      have hmsg_iff : m1.map absBytes = m2.map absBytes ↔ s1.message = s2.message := by
        rw [hm1, hm2]
        cases s1.message <;> cases s2.message <;> simp
        rename_i t1 t2
        constructor
        · intro heq
          change t1.toUTF8.toList = t2.toUTF8.toList at heq
          have h1' := fromUTF8?_toUTF8_toList t1
          have h2' := fromUTF8?_toUTF8_toList t2
          rw [heq] at h1'
          rw [h1'] at h2'
          exact Option.some.inj h2'
        · intro heq; rw [heq]
      by_cases hmeq : s1.message = s2.message
      · have hmt : bmeq = true := by rw [hbmeq, decide_eq_true_eq]; exact hmsg_iff.mpr hmeq
        simp only [hmt, ↓reduceIte]
        have hlen1 : n2.val = s1.details.length := by rw [← hneq, hn1]
        step with details_iter_eq_spec v1 v2 s1 s2 h1 h2 n2 hlen1 hn2 as ⟨b, hb⟩
        rw [hb]
        cases s1; cases s2
        simp only at hceq hmeq
        subst hceq; subst hmeq
        simp
      · have hmf : bmeq = false := by
          rw [hbmeq, decide_eq_false_iff_not]; intro heq; exact hmeq (hmsg_iff.mp heq)
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have hns : s1 ≠ s2 := fun h => hmeq (congrArg UStatus.message h)
        simp [hns]
    · simp only [hneq, ↓reduceIte, WP.spec_ok]
      have hns : s1 ≠ s2 := by
        intro h; apply hneq; apply UScalar.eq_of_val_eq
        rw [hn1, hn2, h]
      simp [hns]
  · have hcf : bceq = false := by
      rw [hbceq, decide_eq_false_iff_not]; intro heq; exact hceq (hcode_iff.mp heq)
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hns : s1 ≠ s2 := fun h => hceq (congrArg UStatus.code h)
    simp [hns]

end UpWireProtobufCore
