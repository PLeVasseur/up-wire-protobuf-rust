-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Scalars
import UpWireProtobufCore.UpCore

/-!
# Message-level helpers (`message.rs`)

Decoders hold absolute offsets into the whole input `bs`; `offScan` reads a Rust offset result as a
GD-1 scan outcome over `L = absBytes bs` (the remainder after the offset, the depth refusal, or
malformed input). Also covers `DecodeError` / `EncodeError` conversions, `representable_len_u64`,
and `bytes_eq`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Wires.Protobuf (readBlock)

namespace UpWireProtobufCore

/-- A decode error as a GD-1 outcome: malformed input is `none`. `OutOfRange` and `InvalidUuid`
are also refusals without a depth overflow, so they map to `none` as well; specs that cannot
produce them state so explicitly. -/
def errScan : message.DecodeError → Option GD1.Scan
  | .Malformed => none
  | .OutOfRange => none
  | .GroupDepthExceeded => some .GroupDepthExceeded
  | .InvalidUuid => none
  | .AuthorityTooLong => none

/-- An absolute end offset over the whole input `L` as a GD-1 outcome. -/
def offScan (L : List UInt8) : core.result.Result Usize message.DecodeError → Option GD1.Scan
  | .Ok p => some (.remainder (L.drop p.val))
  | .Err e => errScan e

theorem decodeerror_clone_spec (x : message.DecodeError) :
    message.DecodeError.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  simp [message.DecodeError.Insts.CoreCloneClone.clone]

theorem skip_error_spec (e : skip.GroupStackLimit) :
    message.skip_error e ⦃ r => (r = .Malformed ∨ r = .GroupDepthExceeded) ∧
      ∀ L p, offScan L (.Err r) = scanResult L (.Err e) ∧ scanResult L (.Err e) ≠ some (.remainder p) ⦄ := by
  cases e <;> simp [message.skip_error, offScan, errScan, scanResult]

theorem decodeerror_from_group_stack_limit_spec (e : skip.GroupStackLimit) :
    message.DecodeError.Insts.CoreConvertFromGroupStackLimit.from e ⦃ r =>
      r = match e with | .Malformed => .Malformed | .GroupDepthExceeded => .GroupDepthExceeded ⦄ := by
  cases e <;> simp [message.DecodeError.Insts.CoreConvertFromGroupStackLimit.from, message.skip_error]

theorem decodeerror_from_varint_error_spec (e : varint.VarintError) :
    message.DecodeError.Insts.CoreConvertFromVarintError.from e ⦃ r =>
      r = match e with | .Malformed => .Malformed | .OutOfRange => .OutOfRange ⦄ := by
  cases e <;> simp [message.DecodeError.Insts.CoreConvertFromVarintError.from]

/-- Canonical `UStatusCode` raw discriminant for each `DecodeError`. -/
def decodeErrorStatusRaw : message.DecodeError → Int32
  | .Malformed => 3
  | .OutOfRange => 11
  | .GroupDepthExceeded => 8
  | .InvalidUuid => 3
  | .AuthorityTooLong => 3

theorem decodeerror_to_status_code_spec (e : message.DecodeError) :
    message.DecodeError.impl.to_status_code e ⦃ c => absCode c = decodeErrorStatusRaw e ⦄ := by
  cases e <;> simp only [message.DecodeError.impl.to_status_code, decodeErrorStatusRaw]
  · exact WP.spec_mono ustatuscode_invalid_argument_spec (fun _ h => h.2)
  · exact WP.spec_mono ustatuscode_out_of_range_spec (fun _ h => h.2)
  · exact WP.spec_mono ustatuscode_resource_exhausted_spec (fun _ h => h.2)
  · exact WP.spec_mono ustatuscode_invalid_argument_spec (fun _ h => h.2)
  · exact WP.spec_mono ustatuscode_invalid_argument_spec (fun _ h => h.2)

/-- Canonical `UStatusCode` raw discriminant for each `EncodeError`. -/
def encodeErrorStatusRaw : message.EncodeError → Int32
  | .OutputTooSmall => 8
  | .MessageTooLong => 11
  | .DetailTooLong _ => 11
  | .InvalidDetail _ reason => decodeErrorStatusRaw reason
  | .InvalidUtf8 => 3

theorem encodeerror_to_status_code_spec (e : message.EncodeError) :
    message.EncodeError.impl.to_status_code e ⦃ c => absCode c = encodeErrorStatusRaw e ⦄ := by
  cases e with
  | OutputTooSmall =>
    simp only [message.EncodeError.impl.to_status_code, encodeErrorStatusRaw]
    exact WP.spec_mono ustatuscode_resource_exhausted_spec (fun _ h => h.2)
  | MessageTooLong =>
    simp only [message.EncodeError.impl.to_status_code, encodeErrorStatusRaw]
    exact WP.spec_mono ustatuscode_out_of_range_spec (fun _ h => h.2)
  | DetailTooLong _ =>
    simp only [message.EncodeError.impl.to_status_code, encodeErrorStatusRaw]
    exact WP.spec_mono ustatuscode_out_of_range_spec (fun _ h => h.2)
  | InvalidDetail _ reason =>
    simp only [message.EncodeError.impl.to_status_code, encodeErrorStatusRaw]
    exact decodeerror_to_status_code_spec reason
  | InvalidUtf8 =>
    simp only [message.EncodeError.impl.to_status_code, encodeErrorStatusRaw]
    exact WP.spec_mono ustatuscode_invalid_argument_spec (fun _ h => h.2)

/-- `skip_unknown`: the GD-1 `skipFieldValue` of the body at `start`, as an absolute offset. -/
theorem skip_unknown_spec (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    message.skip_unknown field wt bs start ⦃ r =>
      offScan (absBytes bs) r = GD1.skipFieldValue field.val wt.val ((absBytes bs).drop start.val) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      ∀ p, r = .Ok p → start.val ≤ p.val ∧ p.val ≤ bs.length ⦄ := by
  unfold message.skip_unknown
  rw [get_from bs start hs]
  simp only [bind_ok]
  obtain ⟨r, hr, hs1, hb⟩ := ok_of_spec (skip_field_spec field wt (bs.drop start))
  rw [hr]
  simp only [bind_ok]
  rw [absBytes_drop] at hs1
  rw [← hs1]
  cases r with
  | Ok n =>
    have hn := hb n rfl
    rw [slice_drop_length] at hn
    have hw : (core.num.Usize.wrapping_add start n).val = start.val + n.val :=
      usize_wadd _ _ (by have := slice_len_le_max bs; omega)
    simp only [lift, bind_ok, WP.spec_ok, offScan, scanResult, hw, List.drop_drop]
    refine ⟨by simp, by simp, by simp, by simp, fun p hp => ?_⟩
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp; rw [hw]; omega
  | Err e =>
    cases e <;> simp [message.skip_error, offScan, errScan, scanResult]

/-- `representable_len_u64` returns `some len64` with `len64.val = len.val` iff `len < 2^31`. -/
@[step]
theorem representable_len_u64_spec (len : Usize) :
    message.representable_len_u64 len ⦃ o =>
      o.map (·.val) = if len.val < 2 ^ 31 then some len.val else none ⦄ := by
  unfold message.representable_len_u64
  by_cases h : len.val < 2 ^ 31
  · have hge : ¬ len ≥ 2147483648#usize := by scalar_tac
    simp only [hge, ↓reduceIte, h]
    step as ⟨r, hok, _⟩
    obtain ⟨narrow, rfl, hnv⟩ := hok (by scalar_tac)
    simp only [lift, bind_ok, WP.spec_ok, Option.map_some, core.convert.num.FromU64U32.from_val_eq,
      hnv]
  · have hge : len ≥ 2147483648#usize := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, Option.map_none, h]

theorem bytes_eq_loop_unfold (idx : Usize) (left right : Slice U8) :
    message.bytes_eq_loop idx left right =
      (do let r ← message.bytes_eq_loop.body left right idx
          match r with
          | ControlFlow.cont i => message.bytes_eq_loop i left right
          | ControlFlow.done b => ok b) := by
  rw [message.bytes_eq_loop, loop.eq_1]
  congr 1
  funext r
  rcases r with i | b <;> rfl

theorem bytes_eq_loop_spec (left right : Slice U8) (hlen : left.length = right.length) :
    ∀ (t : Nat) (idx : Usize),
      left.length - idx.val = t → idx.val ≤ left.length →
      message.bytes_eq_loop idx left right ⦃ b =>
        b = decide ((absBytes left).drop idx.val = (absBytes right).drop idx.val) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro idx ht hle
  rw [bytes_eq_loop_unfold]
  unfold message.bytes_eq_loop.body
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  by_cases hlt : idx.val < left.length
  · have hltl : idx.val < left.val.length := by simpa [Slice.length] using hlt
    have hltr : idx.val < right.val.length := by simp only [Slice.length] at hlen hlt; omega
    rw [List.getElem?_eq_getElem hltl, List.getElem?_eq_getElem hltr]
    have hdl : (absBytes left).drop idx.val =
        UInt8.ofNat (left.val[idx.val]'hltl).val :: (absBytes left).drop (idx.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [absBytes]
    have hdr : (absBytes right).drop idx.val =
        UInt8.ofNat (right.val[idx.val]'hltr).val :: (absBytes right).drop (idx.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [absBytes]
    rw [hdl, hdr]
    by_cases heq : (left.val[idx.val]'hltl) = (right.val[idx.val]'hltr)
    · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
        List.cons.injEq, true_and]
      have hw : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_wadd _ _ (by have := slice_len_le_max left; simp; omega)
      have hrec := ih (left.length - (idx.val + 1)) (by omega)
        (core.num.Usize.wrapping_add idx 1#usize) (by rw [hw]) (by rw [hw]; omega)
      simpa [hw] using hrec
    · have hne : ((left.val[idx.val]'hltl) != (right.val[idx.val]'hltr)) = true := by
        simp [bne_iff_ne, heq]
      have hneu : UInt8.ofNat (left.val[idx.val]'hltl).val ≠
          UInt8.ofNat (right.val[idx.val]'hltr).val := by
        intro hu
        apply heq
        apply UScalar.eq_of_val_eq
        have hl := (left.val[idx.val]'hltl).hBounds
        have hr := (right.val[idx.val]'hltr).hBounds
        have ht := congrArg UInt8.toNat hu
        simp only [UInt8.toNat_ofNat'] at ht
        rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hl),
          Nat.mod_eq_of_lt (by simpa [u8_size] using hr)] at ht
        exact ht
      simp [hne, hneu]
  · have hge : left.val.length ≤ idx.val := by simp [Slice.length] at hlt; omega
    rw [List.getElem?_eq_none hge]
    have hnl : (absBytes left).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.length] at hlt ⊢; omega)
    have hnr : (absBytes right).drop idx.val = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.length] at hlen hlt ⊢; omega)
    simp [hnl, hnr]

/-- `bytes_eq` decides exact byte-slice equality. -/
theorem bytes_eq_spec (left right : Slice U8) :
    message.bytes_eq left right ⦃ b => b = decide (absBytes left = absBytes right) ⦄ := by
  unfold message.bytes_eq
  by_cases hlen : left.length = right.length
  · have heq : Slice.len left = Slice.len right := by
      apply UScalar.eq_of_val_eq; simpa [Slice.len, Slice.length] using hlen
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using bytes_eq_loop_spec left right hlen left.length 0#usize (by simp) (by simp)
  · have hne : (Slice.len left != Slice.len right) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hlen
      have := congrArg UScalar.val h
      simpa [Slice.len, Slice.length] using this
    have hne_bytes : absBytes left ≠ absBytes right := by
      intro h; apply hlen
      have := congrArg List.length h
      simpa using this
    simp [hne, hne_bytes]

end UpWireProtobufCore
