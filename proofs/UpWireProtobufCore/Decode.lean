-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Scalars
import UpWireProtobufCore.Utf8
import UpWireProtobufCore.StatusGD
import UpWireProtobufCore.Message

/-!
# Shared decoder steps

Ported from the C3 status/uri candidate (`c3-status-uri-codecs`); the helpers now live in
`message.rs`. Decoders keep the whole input and an absolute offset. `blockOut` and `endOut` read a Rust
result as the remaining spec bytes, so each helper is stated against the same frozen step that
the profile decoders in `Messages` take.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Basics.Proto
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.multiGoal false

/-- The decoder errors are exactly the profile failures. -/
def absErr : message.DecodeError → Failure
  | .Malformed => .malformed
  | .OutOfRange => .outOfRange
  | .GroupDepthExceeded => .depthExceeded

theorem absErr_injective : Function.Injective absErr := by
  intro a b h; cases a <;> cases b <;> simp_all [absErr]

/-- A body range and the bytes after it. -/
def blockOut (bs : Slice U8) :
    core.result.Result (Usize × Usize) message.DecodeError → Decoded (Bytes × Bytes)
  | .Ok (f, t) => .ok (absRange bs f.val t.val, (absBytes bs).drop t.val)
  | .Err e => .error (absErr e)

/-- The bytes after an end offset. -/
def endOut (bs : Slice U8) : core.result.Result Usize message.DecodeError → Decoded Bytes
  | .Ok t => .ok ((absBytes bs).drop t.val)
  | .Err e => .error (absErr e)

theorem skip_unknown_out_spec (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    message.skip_unknown field wt bs start ⦃ r =>
      endOut bs r = skipGD field.val wt.val ((absBytes bs).drop start.val) ∧
      ∀ t, r = .Ok t → start.val ≤ t.val ∧ t.val ≤ bs.length ⦄ := by
  unfold message.skip_unknown
  rw [get_from bs start hs]
  simp only [bind_ok]
  step with skip_field_spec as ⟨r, hr, hb⟩
  rw [absBytes_drop] at hr
  unfold skipGD
  rw [← hr]
  cases r with
  | Ok p =>
    have hp := hb p rfl
    rw [slice_drop_length] at hp
    have hw : (core.num.Usize.wrapping_add start p).val = start.val + p.val :=
      usize_wadd _ _ (by have := slice_len_le_max bs; omega)
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [scanResult, endOut, hw, List.drop_drop]
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht; rw [hw]; omega
  | Err e =>
    cases e <;> simp [message.skip_error, scanResult, endOut, absErr]

/-- A length-delimited body after a key of wire type `wt`. -/
def blockStep (wt : Nat) (rest : Bytes) : Decoded (Bytes × Bytes) :=
  if wt = 2 then need (readBlock rest) else .error .malformed

theorem blockStep_eq (wt : Nat) (rest : Bytes) :
    (check (wt == 2) >>= fun _ => need (readBlock rest)) = blockStep wt rest := by
  unfold blockStep check
  by_cases h : wt = 2 <;> simp [h] <;> rfl

theorem read_block_spec (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    message.read_block wt bs start ⦃ r =>
      blockOut bs r = blockStep wt.val ((absBytes bs).drop start.val) ∧
      ∀ f t, r = .Ok (f, t) → start.val < f.val ∧ f.val ≤ t.val ∧ t.val ≤ bs.length ⦄ := by
  unfold message.read_block
  by_cases hw : wt.val = 2
  · have hw' : ¬ (wt != 2#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte]
    rw [get_from bs start hs]
    simp only [bind_ok]
    step with read_length_delimited_spec as ⟨o, ho, hb⟩
    rw [absBytes_drop] at ho
    cases o with
    | none =>
      simp only [Option.map_none] at ho
      simp only [WP.spec_ok]
      refine ⟨?_, fun f t h => by cases h⟩
      simp [blockStep, hw, ← ho, need, blockOut, absErr]
    | some p =>
      obtain ⟨h, n⟩ := p
      obtain ⟨h0, hhn⟩ := hb (h, n) rfl
      simp only at h0 hhn
      rw [slice_drop_length] at hhn
      simp only [Option.map_some] at ho
      have hw1 : (core.num.Usize.wrapping_add start h).val = start.val + h.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      have hw2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add start h) n).val =
          start.val + h.val + n.val := by
        rw [usize_wadd _ _ (by rw [hw1]; have := slice_len_le_max bs; omega), hw1]
      simp only [uncurry_apply_pair, lift, bind_ok, WP.spec_ok]
      refine ⟨?_, fun f t hft => ?_⟩
      · simp only [blockStep, hw, ↓reduceIte, ← ho, need, blockOut, hw1, hw2, absRange,
          List.drop_drop, Except.ok.injEq, Prod.mk.injEq]
        exact ⟨by congr 1; omega, trivial⟩
      · simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hft
        obtain ⟨rfl, rfl⟩ := hft
        rw [hw2, hw1]; omega
  · have hw' : (wt != 2#u8) = true := by simp; scalar_tac
    simp only [hw', ↓reduceIte, WP.spec_ok]
    refine ⟨?_, fun f t h => by cases h⟩
    simp [blockStep, hw, blockOut, absErr]

theorem utf8_range_spec (bs : Slice U8) (f t : Usize) (hft : f.val ≤ t.val)
    (ht : t.val ≤ bs.length) :
    message.is_valid_utf8_range bs f t ⦃ r => r = (string? (absRange bs f.val t.val)).isSome ⦄ := by
  have h := is_valid_utf8_range_spec bs f t
  apply WP.spec_mono h
  intro r hr
  rw [string?_isSome_iff]
  cases r <;> cases hv : (toByteArray (absRange bs f.val t.val)).validateUTF8 <;>
    simp_all [ByteArray.validateUTF8_eq_true_iff]

theorem byte_span_spec (bs : Slice U8) (f t : Usize) :
    message.byte_span bs f t ⦃ o => o.map absBytes =
      (if f.val ≤ t.val ∧ t.val ≤ bs.length then some (absRange bs f.val t.val) else none) ⦄ := by
  unfold message.byte_span
  by_cases ht : t.val ≤ bs.length
  · have ht' : ¬ t > Slice.len bs := by scalar_tac
    simp only [ht', ↓reduceIte]
    step with core.slice.Slice.split_at.spec as ⟨head, _, hh1, _, hhv, _⟩
    simp only [core.slice.Slice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    by_cases hf : f.val ≤ t.val
    · have hf' : f ≤ Slice.length head := by scalar_tac
      simp only [hf', ↓reduceIte, WP.spec_ok, Option.map_some, hf, ht, and_self]
      simp [absRange, absBytes, Slice.drop, hhv, List.map_take, List.map_drop, List.drop_take]
    · have hf' : ¬ f ≤ Slice.length head := by scalar_tac
      simp [hf', hf]
  · have ht' : t > Slice.len bs := by scalar_tac
    simp [ht', ht]

end UpWireProtobufCore
