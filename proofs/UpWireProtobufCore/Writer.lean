-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Bytes
import UpWireProtobufCore.Varint
import UpWireProtobufCore.Message

/-!
# Output writers

`Splice out out' offset chunk` says that `out'` is `out` with `chunk` written at `offset` and
every other byte unchanged. Each writer either performs exactly that splice and returns the end
offset, or returns `none` because the chunk does not fit or is not representable.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (varint)

namespace UpWireProtobufCore

/-- `out'` is `out` with `chunk` written at `offset`; all other bytes are unchanged. -/
def Splice (out out' : Slice U8) (offset : Nat) (chunk : List UInt8) : Prop :=
  absBytes out' = (absBytes out).take offset ++ chunk ++ (absBytes out).drop (offset + chunk.length)

/-- A writer outcome for `chunk` at `offset`: the length is preserved and the chunk is written
with its end offset returned exactly when it fits. -/
def Wrote (out : Slice U8) (offset : Nat) (chunk : List UInt8) (r : Option Usize × Slice U8) :
    Prop :=
  r.2.length = out.length ∧
  (if offset + chunk.length ≤ out.length
   then (∃ n : Usize, r.1 = some n ∧ n.val = offset + chunk.length) ∧ Splice out r.2 offset chunk
   else r.1 = none)

/-! ## Composition -/

/-- A writer outcome guarded by a representability flag: the chunk is written exactly when it is
representable and fits, and the length never changes. -/
def Emit (valid : Bool) (out : Slice U8) (offset : Nat) (chunk : List UInt8)
    (r : Option Usize × Slice U8) : Prop :=
  r.2.length = out.length ∧
  (if valid = true ∧ offset + chunk.length ≤ out.length
   then (∃ n : Usize, r.1 = some n ∧ n.val = offset + chunk.length) ∧ Splice out r.2 offset chunk
   else r.1 = none)

theorem emit_of_wrote {out : Slice U8} {offset : Nat} {chunk : List UInt8} {r}
    (h : Wrote out offset chunk r) : Emit true out offset chunk r := by
  simpa [Emit, Wrote] using h

theorem list_splice_seq {α} (L c1 c2 : List α) (off : Nat)
    (h : off + c1.length + c2.length ≤ L.length) :
    (L.take off ++ c1 ++ L.drop (off + c1.length)).take (off + c1.length) ++ c2 ++
      (L.take off ++ c1 ++ L.drop (off + c1.length)).drop (off + c1.length + c2.length) =
    L.take off ++ (c1 ++ c2) ++ L.drop (off + (c1 ++ c2).length) := by
  have hl : (L.take off ++ c1).length = off + c1.length := by simp; omega
  have e1 : (L.take off ++ c1 ++ L.drop (off + c1.length)).take (off + c1.length) =
      L.take off ++ c1 := List.take_left' hl
  have e2 : (L.take off ++ c1 ++ L.drop (off + c1.length)).drop (off + c1.length + c2.length) =
      L.drop (off + (c1 ++ c2).length) := by
    rw [show off + c1.length + c2.length = (L.take off ++ c1).length + c2.length by rw [hl],
      List.drop_length_add_append, List.drop_drop]
    congr 1; simp; omega
  rw [e1, e2]; simp

theorem splice_seq {out out1 out2 : Slice U8} {off : Nat} {c1 c2 : List UInt8}
    (hfit : off + c1.length + c2.length ≤ out.length)
    (h1 : Splice out out1 off c1) (h2 : Splice out1 out2 (off + c1.length) c2) :
    Splice out out2 off (c1 ++ c2) := by
  unfold Splice at *
  rw [h2, h1]
  exact list_splice_seq _ c1 c2 off (by rw [absBytes_length]; exact hfit)

theorem emit_seq {v1 v2 : Bool} {out out1 : Slice U8} {off : Nat} {c1 c2 : List UInt8} {n : Usize}
    {r : Option Usize × Slice U8}
    (h1 : Emit v1 out off c1 (some n, out1)) (h2 : Emit v2 out1 n.val c2 r) :
    Emit (v1 && v2) out off (c1 ++ c2) r := by
  obtain ⟨hl1, h1⟩ := h1
  obtain ⟨hl2, h2⟩ := h2
  dsimp only at hl1 h1
  by_cases hc1 : v1 = true ∧ off + c1.length ≤ out.length
  · rw [ite_eq_left hc1] at h1
    obtain ⟨⟨n', hn', hnv⟩, hs1⟩ := h1
    simp only [Option.some.injEq] at hn'
    subst hn'
    refine ⟨by rw [hl2, hl1], ?_⟩
    rw [hl1, hnv] at h2
    by_cases hc2 : v2 = true ∧ off + c1.length + c2.length ≤ out.length
    · rw [ite_eq_left hc2] at h2
      obtain ⟨⟨m, hm, hmv⟩, hs2⟩ := h2
      have hfit : off + (c1 ++ c2).length ≤ out.length := by rw [List.length_append]; omega
      rw [ite_eq_left ⟨by simp [hc1.1, hc2.1], hfit⟩]
      refine ⟨⟨m, hm, by rw [hmv, List.length_append]; omega⟩, ?_⟩
      exact splice_seq hc2.2 hs1 hs2
    · rw [ite_eq_right hc2] at h2
      rw [ite_eq_right]
      · exact h2
      · intro ⟨hv, hfit⟩
        apply hc2
        rw [Bool.and_eq_true] at hv
        rw [List.length_append] at hfit
        exact ⟨hv.2, by omega⟩
  · rw [ite_eq_right hc1] at h1
    cases h1

theorem emit_stop {v1 : Bool} (v2 : Bool) {out out1 : Slice U8} {off : Nat} {c1 : List UInt8}
    (c2 : List UInt8) (h1 : Emit v1 out off c1 (none, out1)) :
    Emit (v1 && v2) out off (c1 ++ c2) (none, out1) := by
  obtain ⟨hl1, h1⟩ := h1
  refine ⟨hl1, ?_⟩
  by_cases hc : v1 = true ∧ off + c1.length ≤ out.length
  · rw [ite_eq_left hc] at h1
    obtain ⟨⟨_, hn, _⟩, _⟩ := h1
    cases hn
  · rw [ite_eq_right]
    intro ⟨hv, hfit⟩
    apply hc
    rw [Bool.and_eq_true] at hv
    rw [List.length_append] at hfit
    exact ⟨hv.1, by omega⟩

theorem emit_reject (out : Slice U8) (off : Nat) (chunk : List UInt8) :
    Emit false out off chunk (none, out) := by
  simp [Emit]

theorem emit_empty (out : Slice U8) (off : Usize) (h : off.val ≤ out.length) :
    Emit true out off.val [] (some off, out) := by
  simp [Emit, h, Splice]

/-! ## Writers -/

theorem put_byte_spec (out : Slice U8) (offset : Usize) (b : U8) :
    message.put_byte out offset b ⦃ r => Wrote out offset.val [UInt8.ofNat b.val] r ⦄ := by
  unfold message.put_byte
  simp only [core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, bind_ok, Slice.getElem?_Usize_eq]
  by_cases h : offset.val < out.length
  · have hg : out.val[offset.val]? = some (out.val[offset.val]'h) := List.getElem?_eq_getElem h
    simp only [hg, lift, bind_ok, uncurry_apply_pair]
    rw [WP.spec_ok]
    simp only [Wrote, List.length_singleton]
    have hw : (core.num.Usize.wrapping_add offset 1#usize).val = offset.val + 1 :=
      usize_wadd _ _ (by have := slice_len_le_max out; simp; omega)
    refine ⟨by simp [Slice.length], ?_⟩
    rw [ite_eq_left (by omega)]
    refine ⟨⟨_, rfl, hw⟩, ?_⟩
    unfold Splice
    simp only [absBytes, Slice.set_opt_val_eq, set_opt_some]
    rw [List.set_eq_take_append_cons_drop, ite_eq_left h]
    simp [List.map_take, List.map_drop]
  · have hg : out.val[offset.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at h; omega)
    simp only [hg, uncurry_apply_pair]
    rw [WP.spec_ok]
    simp only [Wrote, List.length_singleton]
    refine ⟨by simp [Slice.length, Slice.set_opt, set_opt_none], ?_⟩
    simp [show ¬ (offset.val + 1 ≤ out.length) by omega]

theorem put_bytes_loop_unfold (i : Usize) (out : Slice U8) (src : Slice U8) (a : Usize) :
    message.put_bytes_loop i out src a =
      (do let r ← message.put_bytes_loop.body src i out a
          match r with
          | ControlFlow.cont (j, o, b) => message.put_bytes_loop j o src b
          | ControlFlow.done x => ok x) := by
  rw [message.put_bytes_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨j, o, b⟩ | x <;> rfl

theorem put_bytes_loop_spec (src : Slice U8) :
    ∀ (t : Nat) (i : Usize) (out : Slice U8) (a : Usize),
      src.length - i.val = t → i.val ≤ src.length → a.val ≤ out.length →
      message.put_bytes_loop i out src a ⦃ r =>
        Wrote out a.val ((absBytes src).drop i.val) r ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro i out a ht hi ha
  rw [put_bytes_loop_unfold]
  unfold message.put_bytes_loop.body
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    bind_ok, Slice.getElem?_Usize_eq]
  by_cases hi' : i.val < src.length
  · have hg : src.val[i.val]? = some (src.val[i.val]'hi') := List.getElem?_eq_getElem hi'
    have hd : (absBytes src).drop i.val =
        UInt8.ofNat (src.val[i.val]'hi').val :: (absBytes src).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [absBytes]
    simp only [hg]
    rw [hd]
    by_cases ha' : a.val < out.length
    · have hga : out.val[a.val]? = some (out.val[a.val]'ha') := List.getElem?_eq_getElem ha'
      simp only [hga, lift, bind_ok, uncurry_apply_pair]
      have hwa : (core.num.Usize.wrapping_add a 1#usize).val = a.val + 1 :=
        usize_wadd _ _ (by have := slice_len_le_max out; simp; omega)
      have hwi : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_wadd _ _ (by have := slice_len_le_max src; simp; omega)
      set out1 := out.set_opt a (some (src.val[i.val]'hi')) with hout1
      have hl1 : out1.length = out.length := by simp [hout1, Slice.length]
      have e1 : Emit true out a.val [UInt8.ofNat (src.val[i.val]'hi').val]
          (some (core.num.Usize.wrapping_add a 1#usize), out1) := by
        refine ⟨hl1, ?_⟩
        rw [ite_eq_left ⟨rfl, by simp; omega⟩]
        refine ⟨⟨_, rfl, by simp [hwa]⟩, ?_⟩
        unfold Splice
        simp only [hout1, absBytes, Slice.set_opt_val_eq, set_opt_some]
        rw [List.set_eq_take_append_cons_drop, ite_eq_left ha']
        simp [List.map_take, List.map_drop]
      have := ih (src.length - (i.val + 1)) (by omega) (core.num.Usize.wrapping_add i 1#usize) out1
        (core.num.Usize.wrapping_add a 1#usize) (by rw [hwi]) (by rw [hwi]; omega)
        (by rw [hwa, hl1]; omega)
      rw [hwi] at this
      apply WP.spec_mono this
      intro r hr
      have e2 := emit_of_wrote hr
      rw [hwa] at e2
      have := emit_seq e1 (by simpa [hwa] using e2)
      simpa [Emit, Wrote] using this
    · have hga : out.val[a.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at ha'; omega)
      simp only [hga, bind_ok, uncurry_apply_pair]
      rw [WP.spec_ok]
      simp only [Wrote]
      refine ⟨by simp [Slice.length, Slice.set_opt, set_opt_none], ?_⟩
      have hle : out.length ≤ a.val := by omega
      simp only [List.length_cons]
      rw [ite_eq_right (by intro h; simp only [Slice.length] at hle h; omega)]
      trivial
  · have hg : src.val[i.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at hi'; omega)
    have hnil : (absBytes src).drop i.val = [] := by
      apply List.drop_eq_nil_of_le; simp [Slice.length] at hi' ⊢; omega
    simp only [hg, bind_ok]
    rw [WP.spec_ok]
    simp only [Wrote, hnil, List.length_nil, Nat.add_zero]
    refine ⟨by simp, ?_⟩
    rw [ite_eq_left ha]
    exact ⟨⟨a, rfl, rfl⟩, by simp [Splice]⟩

theorem put_bytes_spec (out : Slice U8) (offset : Usize) (src : Slice U8)
    (hoff : offset.val ≤ out.length) :
    message.put_bytes out offset src ⦃ r => Wrote out offset.val (absBytes src) r ⦄ := by
  unfold message.put_bytes
  have := put_bytes_loop_spec src src.length 0#usize out offset (by simp) (by simp) hoff
  simpa using this

theorem put_varint_spec (out : Slice U8) (offset : Usize) (v : U64) (hoff : offset.val ≤ out.length) :
    message.put_varint out offset v ⦃ r => Wrote out offset.val (varint 10 v.val) r ⦄ := by
  unfold message.put_varint
  step with write_varint_spec as ⟨arr, len, hmap, _, hlen, h10⟩
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hn : len.val ≤ (Array.to_slice arr).length := by simp [Array.to_slice, Slice.length]; omega
  simp only [hn, ↓reduceIte, bind_ok]
  have := put_bytes_spec out offset (Slice.from ((Array.to_slice arr).val.slice 0 len.val) (by scalar_tac)) hoff
  have habs : absBytes (Slice.from ((Array.to_slice arr).val.slice 0 len.val) (by scalar_tac)) =
      varint 10 v.val := by
    rw [← hmap]
    simp [absBytes, Array.to_slice, List.slice, List.map_take]
  rw [habs] at this
  exact this

theorem emit_true_and {out : Slice U8} {off : Nat} {c : List UInt8} {r} (b : Bool)
    (h : Emit (b && true) out off c r) : Emit b out off c r := by
  simpa using h

theorem put_block_spec (out : Slice U8) (offset : Usize) (key : U8) (src : Slice U8) :
    message.put_block out offset key src ⦃ r => Emit (decide (src.length < 2 ^ 31)) out offset.val
      (UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src) r ⦄ := by
  unfold message.put_block
  step with representable_len_u64_spec as ⟨o0, ho0⟩
  by_cases hbig : src.length ≥ 2 ^ 31
  · have hnlt : ¬ (Slice.len src).val < 2 ^ 31 := by
      simp only [Slice.len, Usize.ofNatCore_val_eq]; simp only [Slice.length] at hbig; omega
    simp only [hnlt, ↓reduceIte] at ho0
    cases o0 with
    | some _ => simp at ho0
    | none =>
      simp only [WP.spec_ok]
      have hd : decide (src.length < 2 ^ 31) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hd]; exact emit_reject out offset.val _
  · have hlt : (Slice.len src).val < 2 ^ 31 := by
      simp only [Slice.len, Usize.ofNatCore_val_eq]; simp only [Slice.length] at hbig; omega
    have hd : decide (src.length < 2 ^ 31) = true := by
      rw [decide_eq_true_iff]; omega
    simp only [hlt, ↓reduceIte] at ho0
    cases o0 with
    | none => simp at ho0
    | some len64 =>
      simp only [Option.map_some, Option.some.injEq, Slice.len, Usize.ofNatCore_val_eq] at ho0
      have hlen64 : len64.val = src.length := by simpa [Slice.length] using ho0
      simp only [hd]
      step with put_byte_spec as ⟨o, out1, hr1⟩
      have e1 := emit_of_wrote hr1
      have hshape : UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src =
          [UInt8.ofNat key.val] ++ (varint 10 src.length ++ absBytes src) := by simp
      rw [hshape]
      cases o with
      | none =>
        simp only [WP.spec_ok]
        simpa using emit_stop true (varint 10 src.length ++ absBytes src) e1
      | some next =>
        have hnext : next.val ≤ out1.length := by
          obtain ⟨hl, h1⟩ := hr1
          simp only at hl h1
          by_cases hc : offset.val + 1 ≤ out.length
          · rw [ite_eq_left (by simpa using hc)] at h1
            obtain ⟨⟨n, hn, hnv⟩, _⟩ := h1
            simp only [Option.some.injEq] at hn; subst hn; simp at hnv; omega
          · rw [ite_eq_right (by simpa using hc)] at h1; cases h1
        have hv := put_varint_spec out1 next len64 hnext
        rw [hlen64] at hv
        step with hv as ⟨o2, out2, hr2⟩
        have e2 := emit_of_wrote hr2
        cases o2 with
        | none =>
          simp only [WP.spec_ok]
          simpa using emit_seq e1 (emit_stop true (absBytes src) e2)
        | some body =>
          have hbody : body.val ≤ out2.length := by
            obtain ⟨hl, h2⟩ := hr2
            simp only at hl h2
            by_cases hc : next.val + (varint 10 src.length).length ≤ out1.length
            · rw [ite_eq_left hc] at h2
              obtain ⟨⟨n, hn, hnv⟩, _⟩ := h2
              simp only [Option.some.injEq] at hn; subst hn; omega
            · rw [ite_eq_right hc] at h2; cases h2
          have h3 := put_bytes_spec out2 body src hbody
          apply WP.spec_mono h3
          intro r hr
          simpa using emit_seq e1 (emit_seq e2 (emit_of_wrote hr))

end UpWireProtobufCore
