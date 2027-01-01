-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Uri

/-!
# `up-core::attributes` primitives, `UAttributesRefRel`, and `OwnedAttributesRel`

Covers every newly extracted `up-core` helper used by the `UAttributes` / `UMessage` protobuf
codecs and `ProtobufAttributesCodec` / `ProtobufMessageCodec`: `UMessageType`, `UAttributesError`,
`RefusalCode`, `transport::copy_into`, `AuthorityName::copy_from`, `UUri::copy_from`,
`BoundedText`, `TokenSlot`, `TraceParent`, `UAttributesRef::empty`, and
`UAttributes::{EMPTY, empty_raw, fits_ref, copy_fields_from_ref, copy_from_raw_ref,
as_attributes_ref, source, sink, expose_token, token, traceparent}`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf

namespace UpWireProtobufCore

/-! ## `UMessageType`, `RefusalCode`, `UAttributesError` -/

/-- Map an optional Rust `UMessageType` to the spec `UPProtocol.UMessageType`. -/
def absOptKind : Option up_core.attributes.kind.UMessageType → UPProtocol.UMessageType
  | none => .unspecified
  | some .Publish => .publish
  | some .Request => .request
  | some .Response => .response
  | some .Notification => .notification

/-- Map a Rust `UMessageType` to its non-sentinel spec `UPProtocol.UMessageType`. -/
def absKind (k : up_core.attributes.kind.UMessageType) : UPProtocol.UMessageType :=
  absOptKind (some k)

theorem umessagetype_to_i32_spec (k : up_core.attributes.kind.UMessageType) :
    up_core.attributes.kind.UMessageType.impl.to_i32 k ⦃ r =>
      absI32 r = (UPProtocol.Basics.descriptor (absKind k)).1 ⦄ := by
  cases k <;> simp [up_core.attributes.kind.UMessageType.impl.to_i32, absI32, absKind, absOptKind,
    UPProtocol.Basics.descriptor]

theorem umessagetype_from_i32_spec (raw : I32) :
    up_core.attributes.kind.UMessageType.impl.from_i32 raw ⦃ r =>
      match r with
      | .Ok ok_k => UPProtocol.Basics.kind? (absI32 raw) = some (absOptKind ok_k)
      | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? (absI32 raw) = none ⦄ := by
  unfold up_core.attributes.kind.UMessageType.impl.from_i32 UPProtocol.Basics.kind?
  have hval : ∀ (n : Int), -2 ^ 31 ≤ n → n < 2 ^ 31 →
      ((absI32 raw = Int32.ofInt n) ↔ (raw.val = n)) := by
    intro n hlo hhi
    constructor
    · intro h
      have hi := congrArg Int32.toInt h
      have hr : (absI32 raw).toInt = raw.val := by
        unfold absI32; apply Int32.toInt_ofInt_of_le <;> scalar_tac
      rw [hr, Int32.toInt_ofInt_of_le hlo hhi] at hi
      exact hi
    · intro h; simp [absI32, h]
  split
  · simp only [absI32, absOptKind, WP.spec_ok]; decide
  · simp only [absI32, absOptKind, WP.spec_ok]; decide
  · simp only [absI32, absOptKind, WP.spec_ok]; decide
  · simp only [absI32, absOptKind, WP.spec_ok]; decide
  · simp only [absI32, absOptKind, WP.spec_ok]; decide
  · rename_i h0 h1 h2 h3 h4
    have h0v : raw.val ≠ 0 := fun h => h0 (IScalar.eq_of_val_eq h)
    have h1v : raw.val ≠ 1 := fun h => h1 (IScalar.eq_of_val_eq h)
    have h2v : raw.val ≠ 2 := fun h => h2 (IScalar.eq_of_val_eq h)
    have h3v : raw.val ≠ 3 := fun h => h3 (IScalar.eq_of_val_eq h)
    have h4v : raw.val ≠ 4 := fun h => h4 (IScalar.eq_of_val_eq h)
    have h0i : absI32 raw ≠ 0 := fun h => h0v ((hval 0 (by omega) (by omega)).mp h)
    have h1i : absI32 raw ≠ 1 := fun h => h1v ((hval 1 (by omega) (by omega)).mp h)
    have h2i : absI32 raw ≠ 2 := fun h => h2v ((hval 2 (by omega) (by omega)).mp h)
    have h3i : absI32 raw ≠ 3 := fun h => h3v ((hval 3 (by omega) (by omega)).mp h)
    have h4i : absI32 raw ≠ 4 := fun h => h4v ((hval 4 (by omega) (by omega)).mp h)
    simp [h0i, h1i, h2i, h3i, h4i]

theorem refusal_code_invalid_argument_spec :
    up_core.status.RefusalCode.impl.INVALID_ARGUMENT.refused_code = .InvalidArgument := by
  unfold up_core.status.RefusalCode.impl.INVALID_ARGUMENT; rfl

theorem refusal_code_resource_exhausted_spec :
    up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED.refused_code = .ResourceExhausted := by
  unfold up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED; rfl

theorem refusal_code_to_status_code_spec (c : up_core.status.RefusalCode) :
    up_core.status.RefusalCode.impl.to_status_code c ⦃ s =>
      s.raw.val = ucodeNum c.refused_code ⦄ := by
  unfold up_core.status.RefusalCode.impl.to_status_code
  exact ustatuscode_from_code_spec c.refused_code

/-- Canonical `UStatusCode` raw discriminant for each `UAttributesError`. -/
def attrsErrorStatusRaw : up_core.attributes.UAttributesError → Int32
  | .UnknownMessageType => 3
  | .UnknownPriority => 3
  | .EncodingTooWide => 3
  | .TokenTooLong => 8
  | .TraceParentTooLong => 8

theorem uattributes_error_refusal_code_spec (e : up_core.attributes.UAttributesError) :
    up_core.attributes.UAttributesError.impl.refusal_code e ⦃ r =>
      (ucodeNum r.refused_code = (attrsErrorStatusRaw e).toInt) ∧
      (r.refused_code = .InvalidArgument ∨ r.refused_code = .ResourceExhausted) ⦄ := by
  cases e <;> simp [up_core.attributes.UAttributesError.impl.refusal_code,
    up_core.status.RefusalCode.impl.INVALID_ARGUMENT,
    up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED, ucodeNum, attrsErrorStatusRaw]

theorem uattributes_error_to_status_code_spec (e : up_core.attributes.UAttributesError) :
    up_core.attributes.UAttributesError.impl.to_status_code e ⦃ c =>
      absCode c = attrsErrorStatusRaw e ⦄ := by
  unfold up_core.attributes.UAttributesError.impl.to_status_code
  cases e <;> simp [up_core.attributes.UAttributesError.impl.refusal_code,
    up_core.status.RefusalCode.impl.INVALID_ARGUMENT,
    up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
    up_core.status.RefusalCode.impl.to_status_code,
    up_core.status.UStatusCode.impl.from_code,
    up_core.status.UCode.impl.to_i32, absCode, attrsErrorStatusRaw]

/-! ## Slice fill, `transport::copy_into`, `UUri::copy_from`, `copy_uuri_into` -/

theorem slice_fill_u8_eq (out : Slice U8) (b : U8) :
    core.slice.Slice.fill core.clone.CloneU8 out b =
      ok (Slice.from (List.replicate out.val.length b) (by simp)) := by
  obtain ⟨s, hs, _, hv⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 out b
    (by change WP.spec (ok b) _; exact (WP.spec_ok _).mpr rfl))
  rw [hs]
  congr 1
  apply Slice.ext
  simpa using hv

private theorem list_setSlice_eq (dst src : List U8) (off : Nat) (h : off + src.length ≤ dst.length) :
    List.setSlice! dst off src = dst.take off ++ src ++ dst.drop (off + src.length) := by
  apply List.ext_getElem
  · simp only [List.length_setSlice!, List.length_append, List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    have hj : j < dst.length := by rwa [List.length_setSlice!] at hj1
    have htake : (dst.take off).length = off := by simp; omega
    by_cases h1 : j < off
    · have hp : (List.setSlice! dst off src)[j]'hj1 = dst[j]'hj := by simp_lists
      rw [hp, List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      exact (List.getElem_take).symm
    · by_cases h2 : j < off + src.length
      · have hm : (List.setSlice! dst off src)[j]'hj1 = src[j - off]'(by omega) := by simp_lists
        rw [hm, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        congr 1; omega
      · have hs : (List.setSlice! dst off src)[j]'hj1 = dst[j]'hj := by simp_lists
        rw [hs, List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, htake, List.getElem_drop]
        congr 1; omega

theorem transport_copy_into_spec (dst : Slice U8) (offset : Usize) (src : Slice U8) :
    up_core.transport.copy_into dst offset src ⦃ r =>
      if offset.val + src.val.length ≤ dst.val.length then
        r.1 = true ∧
        r.2.val = dst.val.take offset.val ++ src.val ++ dst.val.drop (offset.val + src.val.length)
      else
        r.1 = false ∧ r.2 = dst ⦄ := by
  unfold up_core.transport.copy_into
  have hadd := Usize.checked_add_bv_spec offset (Slice.len src)
  have hlen : (Slice.len src).val = src.val.length := Slice.len_val src
  cases hc : Usize.checked_add offset (Slice.len src) with
  | none =>
    rw [hc] at hadd; simp only at hadd
    have hmax : dst.val.length ≤ Usize.max := slice_len_le_max dst
    have hnf : ¬ offset.val + src.val.length ≤ dst.val.length := by omega
    simp [lift, hc, hnf]
  | some stop =>
    rw [hc] at hadd
    obtain ⟨_, hs, _⟩ := hadd
    have hsval : stop.val = offset.val + src.val.length := by omega
    simp only [lift, hc, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.get_mut, Slice.length]
    by_cases hf : offset.val + src.val.length ≤ dst.val.length
    · have hcond : offset ≤ stop ∧ stop.val ≤ dst.val.length := ⟨by scalar_tac, by omega⟩
      have hslice_len : (dst.val.slice offset.val stop.val).length = src.val.length := by
        simp [List.slice, List.length_drop, List.length_take]; omega
      have heq_len :
          Slice.len (Slice.from (dst.val.slice offset.val stop.val) (by scalar_tac)) =
            Slice.len src := by
        apply UScalar.eq_of_val_eq
        simp [hslice_len]
      have hbytes_len : src.val.length = stop.val - offset.val := by omega
      simp only [hcond, and_self, ↓reduceIte, bind_ok, uncurry_apply_pair,
        core.slice.Slice.copy_from_slice, heq_len, WP.spec_ok, hf, true_and]
      rw [dite_eq_left_of_eq_true (eq_true hbytes_len), Slice.from_val]
      exact list_setSlice_eq dst.val src.val offset.val hf
    · have hcond : ¬ (offset ≤ stop ∧ stop.val ≤ dst.val.length) := fun ⟨_, h2⟩ => hf (by omega)
      simp only [hcond, ↓reduceIte, bind_ok, hf]
      exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

theorem authority_copy_from_spec (self src : up_core.uri.AuthorityName) :
    up_core.uri.authority.AuthorityName.impl.copy_from self src ⦃ r => r = src ⦄ := by
  unfold up_core.uri.authority.AuthorityName.impl.copy_from
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with transport_copy_into_spec (Array.to_slice self.octets) 0#usize (Array.to_slice src.octets)
    as ⟨b, rs, hspec⟩
  split at hspec
  · have hrs : rs.val = src.octets.val := by
      rw [hspec.2]; simp [Array.to_slice]
    have hoct : Array.from_slice self.octets rs = src.octets := by
      apply (Array.eq_iff _ _).mpr
      rw [Array.from_slice_val _ _ (by rw [hrs]; simp), hrs]
    cases src
    simp only [hoct]
  · rename_i hneg
    exfalso; apply hneg; simp [Array.to_slice]

theorem uuri_copy_from_spec (self src : up_core.uri.UUri) :
    up_core.uri.UUri.impl.copy_from self src ⦃ r => r = src ⦄ := by
  unfold up_core.uri.UUri.impl.copy_from
  step with authority_copy_from_spec self.authority_field src.authority_field as ⟨a, ha⟩
  subst ha; cases src; rfl

theorem copy_uuri_into_spec (dst address : Option up_core.uri.UUri) :
    up_core.attributes.owned.copy_uuri_into dst address ⦃ r => r = address ⦄ := by
  unfold up_core.attributes.owned.copy_uuri_into
  cases address with
  | none => simp [WP.spec_ok]
  | some src =>
    cases dst with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
        up_core.uri.authority.AuthorityName.impl.empty, up_core.uri.EntityId.impl.from_packed,
        up_core.uri.UUri.impl.from_packed_fields, bind_ok]
      step with uuri_copy_from_spec _ src as ⟨u, hu⟩
      simp [hu]
    | some target =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        bind_ok]
      step with uuri_copy_from_spec target src as ⟨u, hu⟩
      simp [hu]

/-! ## `BoundedText`, `TokenSlot`, `TraceParent` -/

/-- A slice fits in `BoundedText<N>` (`≤ N` and `≤ u32::MAX`). -/
abbrev TextFits (N : Usize) (text : Slice U8) : Prop :=
  text.length ≤ N.val ∧ text.length ≤ 4294967295

theorem max_text_len_val : up_core.attributes.text.MAX_TEXT_LEN.val = 4294967295 := by
  unfold up_core.attributes.text.MAX_TEXT_LEN; rfl

/-- Stored bytes read back by `BoundedText::as_bytes`. -/
def storedText {N : Usize} (t : up_core.attributes.text.BoundedText N) : Bytes :=
  if t.length.val ≤ N.val then (absArr t.bytes).take t.length.val else []

theorem bounded_zero_spec (N : Usize) :
    (up_core.attributes.text.BoundedText.impl.ZERO N).length.val = 0 ∧
    storedText (up_core.attributes.text.BoundedText.impl.ZERO N) = [] := by
  simp [up_core.attributes.text.BoundedText.impl.ZERO, storedText]

theorem bounded_as_bytes_spec {N : Usize} (t : up_core.attributes.text.BoundedText N) :
    up_core.attributes.text.BoundedText.impl.as_bytes t ⦃ r =>
      absBytes r = storedText t ∧
      (t.length.val ≤ N.val → r.length = t.length.val) ⦄ := by
  unfold up_core.attributes.text.BoundedText.impl.as_bytes storedText
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hcast : (UScalar.cast .Usize t.length).val = t.length.val := by
    rw [UScalar.cast_val_eq]
    have ht : t.length.val < 2 ^ 32 := by have := t.length.hBounds; simpa [u32_size] using this
    have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      have := usize_size_ge; rwa [UScalar.size_def] at this
    exact Nat.mod_eq_of_lt (by omega)
  have hlen : (Array.to_slice t.bytes).val.length = N.val := by simp [Array.to_slice]
  have hblen : t.bytes.val.length = N.val := by simp
  by_cases hle : t.length.val ≤ N.val
  · have hcond : (UScalar.cast .Usize t.length).val ≤ (Array.to_slice t.bytes).val.length := by omega
    simp only [hcond, ↓reduceIte, bind_ok, hle, WP.spec_ok]
    refine ⟨?_, fun _ => ?_⟩
    · simp only [absBytes, absArr, Array.to_slice, Slice.from_val, List.slice, List.drop_zero,
        Nat.sub_zero, hcast, List.map_take]
    · simp only [Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
        List.length_take, hcast, Array.to_slice, hblen]
      omega
  · have hcond : ¬ (UScalar.cast .Usize t.length).val ≤ (Array.to_slice t.bytes).val.length := by omega
    simp only [hcond, ↓reduceIte, bind_ok, hle, WP.spec_ok]
    exact ⟨by simp [absBytes, Array.to_slice, Std.Array.empty], False.elim⟩

theorem bounded_clear_spec {N : Usize} (t : up_core.attributes.text.BoundedText N) :
    up_core.attributes.text.BoundedText.impl.clear t ⦃ r =>
      r.length.val = 0 ∧ storedText r = [] ∧ r.bytes = Array.repeat N 0#u8 ⦄ := by
  unfold up_core.attributes.text.BoundedText.impl.clear
  simp only [lift, bind_ok, Array.to_slice_mut, slice_fill_u8_eq, uncurry_apply_pair, WP.spec_ok]
  have hlen : (Slice.from (List.replicate (Array.to_slice t.bytes).val.length 0#u8)
      (by simp [Array.to_slice]; scalar_tac)).val.length = N.val := by
    simp [Array.to_slice]
  have hbytes : Array.from_slice t.bytes
      (Slice.from (List.replicate (Array.to_slice t.bytes).val.length 0#u8)
        (by simp [Array.to_slice]; scalar_tac)) = Array.repeat N 0#u8 := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ hlen]
    simp [Array.to_slice, Array.repeat]
  simp only [storedText, show (0#u32).val = 0 from rfl, Nat.zero_le, ↓reduceIte, List.take_zero,
    hbytes, and_self]

theorem bounded_copy_from_bytes_spec {N : Usize} (t : up_core.attributes.text.BoundedText N)
    (text : Slice U8) :
    up_core.attributes.text.BoundedText.impl.copy_from_bytes t text ⦃ r =>
      if TextFits N text then
        r.length.val = text.length ∧ r.length.val ≤ N.val ∧ storedText r = absBytes text
      else r = t ⦄ := by
  unfold up_core.attributes.text.BoundedText.impl.copy_from_bytes
  by_cases hgt : text.length > N.val
  · have hgt' : Slice.len text > N := by scalar_tac
    have hnf : ¬ TextFits N text := fun h => by have := h.1; omega
    simp [hgt', hnf]
  · have hleN : text.length ≤ N.val := by omega
    have hgt' : ¬ Slice.len text > N := by scalar_tac
    simp only [hgt', ↓reduceIte]
    step with usize_to_u32_spec (Slice.len text) as ⟨o, ho⟩
    have hsl : (Slice.len text).val = text.length := Slice.len_val text
    rw [hsl] at ho
    by_cases h32 : text.length ≤ 4294967295
    · have hfit : TextFits N text := ⟨hleN, h32⟩
      simp only [h32, ↓reduceIte] at ho
      cases o with
      | none => simp at ho
      | some len32 =>
        simp only [Option.map_some, Option.some.injEq] at ho
        simp only [lift, bind_ok, Array.to_slice_mut, slice_fill_u8_eq, uncurry_apply_pair]
        let filled := Slice.from (List.replicate (Array.to_slice t.bytes).val.length 0#u8)
          (by simp [Array.to_slice]; scalar_tac)
        step with transport_copy_into_spec filled 0#usize text as ⟨b, s2, hs2⟩
        split at hs2
        swap
        · rename_i hneg
          exfalso; apply hneg
          simp only [Slice.from_val, List.length_replicate, Array.to_slice, Slice.length,
            Nat.zero_add] at hleN ⊢
          have : t.bytes.val.length = N.val := by simp
          omega
        have hs2_len : s2.val.length = N.val := by
          rw [hs2.2]
          simp only [List.length_append, List.length_take, List.length_drop, Slice.from_val,
            List.length_replicate, Array.to_slice]
          have hbl : t.bytes.val.length = N.val := by simp
          have htl : text.val.length ≤ N.val := by simpa [Slice.length] using hleN
          omega
        rw [ite_eq_left hfit]
        refine ⟨ho, by omega, ?_⟩
        unfold storedText
        simp only [show len32.val ≤ N.val by omega, ↓reduceIte]
        have harr : (Array.from_slice t.bytes s2).val = s2.val :=
          Array.from_slice_val t.bytes s2 hs2_len
        simp only [absArr, harr, hs2.2, ho, List.take_zero, List.nil_append, List.map_append]
        have htl : (List.map (fun b => UInt8.ofNat b.val) text.val).length = text.length := by
          simp [Slice.length]
        rw [List.take_left' htl]; rfl
    · have hnf : ¬ TextFits N text := fun h => h32 h.2
      simp only [h32, ↓reduceIte] at ho
      cases o with
      | some _ => simp at ho
      | none => simp [hnf]

theorem token_slot_empty_spec (N : Usize) :
    (up_core.attributes.text.TokenSlot.impl.EMPTY N).present = false ∧
    (up_core.attributes.text.TokenSlot.impl.EMPTY N).text.length.val = 0 := by
  simp [up_core.attributes.text.TokenSlot.impl.EMPTY, up_core.attributes.text.BoundedText.impl.ZERO]

theorem token_slot_as_bytes_spec {N : Usize} (slot : up_core.attributes.text.TokenSlot N) :
    up_core.attributes.text.TokenSlot.impl.as_bytes slot ⦃ o =>
      o.map absBytes = if slot.present then some (storedText slot.text) else none ⦄ := by
  unfold up_core.attributes.text.TokenSlot.impl.as_bytes
  cases hp : slot.present
  · simp [WP.spec_ok]
  · simp only [↓reduceIte]
    step with bounded_as_bytes_spec slot.text as ⟨s, hs, _⟩
    simp [hs]

theorem token_slot_put_into_spec {N : Usize} (slot : up_core.attributes.text.TokenSlot N)
    (bytes : Option (Slice U8)) (hfit : ∀ s, bytes = some s → TextFits N s) :
    up_core.attributes.text.TokenSlot.impl.put_into slot bytes ⦃ r =>
      (if r.present then some (storedText r.text) else none) = bytes.map absBytes ∧
      (r.present = true → r.text.length.val ≤ N.val) ⦄ := by
  unfold up_core.attributes.text.TokenSlot.impl.put_into
  cases bytes with
  | none =>
    cases hp : slot.present
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hp]
      exact ⟨rfl, fun h => by cases h⟩
    · simp only [↓reduceIte]
      step with bounded_clear_spec slot.text as ⟨bt, _, _, _⟩
      exact ⟨rfl, fun h => by cases h⟩
  | some text =>
    have hf := hfit text rfl
    step with bounded_copy_from_bytes_spec slot.text text as ⟨bt, hbt⟩
    rw [ite_eq_left hf] at hbt
    simp only [↓reduceIte, Option.map_some]
    exact ⟨congrArg some hbt.2.2, fun _ => hbt.2.1⟩

theorem traceparent_as_bytes_spec {N : Usize} (tp : up_core.attributes.trace.TraceParent N) :
    up_core.attributes.trace.TraceParent.impl.as_bytes tp ⦃ r =>
      absBytes r = storedText tp.text ∧
      (tp.text.length.val ≤ N.val → r.length = tp.text.length.val) ⦄ :=
  bounded_as_bytes_spec tp.text

theorem traceparent_put_into_spec {N : Usize}
    (dst : Option (up_core.attributes.trace.TraceParent N))
    (bytes : Option (Slice U8)) (hfit : ∀ s, bytes = some s → TextFits N s) :
    up_core.attributes.trace.TraceParent.impl.put_into dst bytes ⦃ r =>
      r.map (fun tp => storedText tp.text) = bytes.map absBytes ∧
      (∀ tp, r = some tp → tp.text.length.val ≤ N.val) ⦄ := by
  unfold up_core.attributes.trace.TraceParent.impl.put_into
  cases bytes with
  | none =>
    cases dst with
    | none => simp [WP.spec_ok]
    | some stored =>
      step with bounded_clear_spec stored.text as ⟨_, _, _, _⟩
      simp
  | some text =>
    have hf := hfit text rfl
    cases dst with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, bind_ok]
      step with bounded_copy_from_bytes_spec (up_core.attributes.text.BoundedText.impl.ZERO N) text
        as ⟨bt, hbt⟩
      rw [ite_eq_left hf] at hbt
      refine ⟨by simp [hbt.2.2], fun tp htp => ?_⟩
      simp only [Option.some.injEq] at htp; subst htp; exact hbt.2.1
    | some stored =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        bind_ok]
      step with bounded_copy_from_bytes_spec stored.text text as ⟨bt, hbt⟩
      rw [ite_eq_left hf] at hbt
      refine ⟨by simp [hbt.2.2], fun tp htp => ?_⟩
      simp only [Option.some.injEq] at htp; subst htp; exact hbt.2.1

/-! ## `UAttributesRef` and `UAttributes<TOKEN_CAP, TRACE_CAP>` -/

/-- Spec `DecodedAttributes` represented by a Rust `UAttributesRef` (with `kind` in `0..=4` and
valid UTF-8 `token`/`traceparent`). -/
structure UAttributesRefRel (r : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) : Prop where
  id : r.id.map absUuid = a.id
  kind : (UPProtocol.Basics.descriptor (absOptKind r.kind)).1 = a.kind
  source : match r.source, a.source with
    | none, none => True
    | some ru, some su => UUriRel ru su
    | _, _ => False
  sink : match r.sink, a.sink with
    | none, none => True
    | some ru, some su => UUriRel ru su
    | _, _ => False
  priority : absI32 r.priority = a.priority
  ttl : r.ttl.val = a.ttl.val
  permission_level : r.permission_level.map (·.val) = a.permissionLevel.map (·.val)
  commstatus : r.commstatus.map absCode = a.commstatus
  request_id : r.request_id.map absUuid = a.requestId
  token : r.token.map absBytes = a.token.map (fun s => s.toUTF8.toList)
  traceparent : r.traceparent.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList)
  encoding : r.encoding.map (·.val) = a.encoding.map (·.val)

/-- Refinement relation for an owned `up_core::UAttributes<TOKEN_CAP, TRACE_CAP>`. -/
structure OwnedAttributesRel {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) : Prop where
  id : o.id.map absUuid = a.id
  kind : (UPProtocol.Basics.descriptor (absOptKind o.kind)).1 = a.kind
  source : match o.source, a.source with
    | none, none => True
    | some ru, some su => UUriRel ru su
    | _, _ => False
  sink : match o.sink, a.sink with
    | none, none => True
    | some ru, some su => UUriRel ru su
    | _, _ => False
  priority : absI32 o.priority = a.priority
  ttl : o.ttl.val = a.ttl.val
  permission_level : o.permission_level.map (·.val) = a.permissionLevel.map (·.val)
  commstatus : o.commstatus.map absCode = a.commstatus
  request_id : o.request_id.map absUuid = a.requestId
  token : (if o.token.present then some (storedText o.token.text) else none) =
      a.token.map (fun s => s.toUTF8.toList)
  traceparent : o.traceparent.map (fun tp => storedText tp.text) =
      a.traceparent.map (fun s => s.toUTF8.toList)
  encoding : o.encoding.map (·.val) = a.encoding.map (·.val)

theorem uattributes_ref_empty_spec :
    up_core.attributes.header.UAttributesRef.impl.empty ⦃ r =>
      UAttributesRefRel r {} ⦄ := by
  unfold up_core.attributes.header.UAttributesRef.impl.empty
  simp only [WP.spec_ok]
  exact ⟨rfl, rfl, trivial, trivial, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem text_too_long_spec (bytes : Option (Slice U8)) (limit : Usize) :
    up_core.attributes.owned.text_too_long bytes limit ⦃ b =>
      b = decide (∃ s, bytes = some s ∧ ¬ TextFits limit s) ⦄ := by
  unfold up_core.attributes.owned.text_too_long
  cases bytes with
  | none => simp [WP.spec_ok]
  | some s =>
    have hsl : (Slice.len s).val = s.length := Slice.len_val s
    by_cases h1 : Slice.len s > limit
    · have h1v : s.length > limit.val := by rw [← hsl]; exact h1
      have hnf : ¬ TextFits limit s := fun h => by have := h.1; omega
      simp only [h1, ↓reduceIte, WP.spec_ok]
      exact (decide_eq_true ⟨s, rfl, hnf⟩).symm
    · have hle1 : s.length ≤ limit.val := by rw [← hsl]; scalar_tac
      by_cases h2 : Slice.len s > up_core.attributes.text.MAX_TEXT_LEN
      · have h2v : s.length > 4294967295 := by
          rw [← hsl, ← max_text_len_val]; exact h2
        have hnf : ¬ TextFits limit s := fun h => by have := h.2; omega
        simp only [h1, h2, ↓reduceIte, WP.spec_ok]
        exact (decide_eq_true ⟨s, rfl, hnf⟩).symm
      · have hle2 : s.length ≤ 4294967295 := by
          have : (Slice.len s).val ≤ up_core.attributes.text.MAX_TEXT_LEN.val := by scalar_tac
          rw [hsl, max_text_len_val] at this; exact this
        have hf : TextFits limit s := ⟨hle1, hle2⟩
        simp only [h1, h2, ↓reduceIte, WP.spec_ok]
        exact (decide_eq_false (by rintro ⟨t, ht, hb⟩; cases ht; exact hb hf)).symm

theorem uattributes_empty_raw_spec (T R : Usize) :
    up_core.attributes.owned.UAttributes.impl.empty_raw T R ⦃ o =>
      OwnedAttributesRel o {} ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.empty_raw
  simp only [WP.spec_ok]
  exact ⟨rfl, rfl, trivial, trivial, by simp [absI32], rfl, rfl, rfl, rfl,
    by simp [up_core.attributes.text.TokenSlot.impl.EMPTY], rfl, rfl⟩

theorem uattributes_empty_spec (T R : Usize) :
    up_core.attributes.owned.UAttributes.impl.EMPTY T R ⦃ o =>
      OwnedAttributesRel o {} ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.EMPTY
  exact uattributes_empty_raw_spec T R

theorem uattributes_fits_ref_spec (T R : Usize) (view : up_core.attributes.header.UAttributesRef) :
    up_core.attributes.owned.UAttributes.impl.fits_ref T R view ⦃ r =>
      match r with
      | .Ok _ => (∀ s, view.token = some s → TextFits T s) ∧
          (∀ s, view.traceparent = some s → TextFits R s)
      | .Err .TokenTooLong => ∃ s, view.token = some s ∧ ¬ TextFits T s
      | .Err .TraceParentTooLong => (∀ s, view.token = some s → TextFits T s) ∧
          ∃ s, view.traceparent = some s ∧ ¬ TextFits R s
      | .Err _ => False ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.fits_ref
  step with text_too_long_spec view.token T as ⟨bt, hbt⟩
  by_cases htok : ∃ s, view.token = some s ∧ ¬ TextFits T s
  · have hbt' : bt = true := by rw [hbt, decide_eq_true htok]
    simp only [hbt', ↓reduceIte, WP.spec_ok]
    exact htok
  · have hbt' : bt = false := by rw [hbt, decide_eq_false htok]
    have htok_ok : ∀ s, view.token = some s → TextFits T s := by
      intro s hs; by_contra hnf; exact htok ⟨s, hs, hnf⟩
    simp only [hbt', Bool.false_eq_true, ↓reduceIte]
    step with text_too_long_spec view.traceparent R as ⟨br, hbr⟩
    by_cases htr : ∃ s, view.traceparent = some s ∧ ¬ TextFits R s
    · have hbr' : br = true := by rw [hbr, decide_eq_true htr]
      simp only [hbr', ↓reduceIte, WP.spec_ok]
      exact ⟨htok_ok, htr⟩
    · have hbr' : br = false := by rw [hbr, decide_eq_false htr]
      have htr_ok : ∀ s, view.traceparent = some s → TextFits R s := by
        intro s hs; by_contra hnf; exact htr ⟨s, hs, hnf⟩
      simp only [hbr', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨htok_ok, htr_ok⟩

theorem uattributes_copy_fields_from_ref_spec {T R : Usize}
    (self : up_core.attributes.owned.UAttributes T R)
    (view : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes)
    (hrel : UAttributesRefRel view a)
    (htok : ∀ s, view.token = some s → TextFits T s)
    (htr : ∀ s, view.traceparent = some s → TextFits R s) :
    up_core.attributes.owned.UAttributes.impl.copy_fields_from_ref self view ⦃ o =>
      OwnedAttributesRel o a ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.copy_fields_from_ref
  step with token_slot_put_into_spec self.token view.token htok as ⟨ts, hts, _⟩
  step with traceparent_put_into_spec self.traceparent view.traceparent htr as ⟨tp, htp, _⟩
  step with copy_uuri_into_spec self.source view.source as ⟨src, hsrc⟩
  step with copy_uuri_into_spec self.sink view.sink as ⟨dst, hdst⟩
  subst hsrc; subst hdst
  exact ⟨hrel.id, hrel.kind, hrel.source, hrel.sink, hrel.priority, hrel.ttl,
    hrel.permission_level, hrel.commstatus, hrel.request_id,
    by rw [hts, hrel.token], by rw [htp, hrel.traceparent], hrel.encoding⟩

theorem uattributes_copy_from_raw_ref_spec {T R : Usize}
    (self : up_core.attributes.owned.UAttributes T R)
    (view : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes)
    (hrel : UAttributesRefRel view a) :
    up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref self view ⦃ r =>
      match r with
      | (.Ok _, out') => OwnedAttributesRel out' a
      | (.Err e, out') => out' = self ∧
          ((e = .TokenTooLong ∧ ∃ s, view.token = some s ∧ ¬ TextFits T s) ∨
           (e = .TraceParentTooLong ∧ ∃ s, view.traceparent = some s ∧ ¬ TextFits R s)) ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref
  step with uattributes_fits_ref_spec T R view as ⟨rf, hrf⟩
  cases rf with
  | Ok _ =>
    step with uattributes_copy_fields_from_ref_spec self view a hrel hrf.1 hrf.2 as ⟨out', hout'⟩
    exact hout'
  | Err e =>
    cases e with
    | TokenTooLong => rw [WP.spec_ok]; exact ⟨rfl, Or.inl ⟨rfl, hrf⟩⟩
    | TraceParentTooLong => rw [WP.spec_ok]; exact ⟨rfl, Or.inr ⟨rfl, hrf.2⟩⟩
    | UnknownMessageType => exact absurd hrf id
    | UnknownPriority => exact absurd hrf id
    | EncodingTooWide => exact absurd hrf id

theorem uattributes_source_spec {T R : Usize} (o : up_core.attributes.owned.UAttributes T R) :
    up_core.attributes.owned.UAttributes.impl.source o ⦃ r => r = o.source ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.source
  cases o.source <;> simp

theorem uattributes_sink_spec {T R : Usize} (o : up_core.attributes.owned.UAttributes T R) :
    up_core.attributes.owned.UAttributes.impl.sink o ⦃ r => r = o.sink ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.sink
  cases o.sink <;> simp

theorem uattributes_expose_token_spec {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R) :
    up_core.attributes.owned.UAttributes.impl.expose_token o ⦃ r =>
      r.map absBytes = if o.token.present then some (storedText o.token.text) else none ⦄ :=
  token_slot_as_bytes_spec o.token

theorem uattributes_token_spec {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R) :
    up_core.attributes.owned.UAttributes.impl.token o ⦃ r =>
      r.map absBytes = if o.token.present then some (storedText o.token.text) else none ⦄ :=
  uattributes_expose_token_spec o

theorem uattributes_traceparent_spec {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R) :
    up_core.attributes.owned.UAttributes.impl.traceparent o ⦃ r =>
      r.map absBytes = o.traceparent.map (fun tp => storedText tp.text) ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.traceparent
  cases o.traceparent with
  | none => simp [WP.spec_ok]
  | some tp =>
    step with traceparent_as_bytes_spec tp as ⟨s, hs, _⟩
    simp [hs]

theorem uattributes_as_attributes_ref_spec {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes)
    (h : OwnedAttributesRel o a) :
    up_core.attributes.owned.UAttributes.impl.as_attributes_ref o ⦃ view =>
      UAttributesRefRel view a ⦄ := by
  unfold up_core.attributes.owned.UAttributes.impl.as_attributes_ref
  step with uattributes_source_spec o as ⟨src, hsrc⟩
  step with uattributes_sink_spec o as ⟨dst, hdst⟩
  step with uattributes_token_spec o as ⟨tok, htok⟩
  step with uattributes_traceparent_spec o as ⟨tp, htp⟩
  subst hsrc; subst hdst
  exact ⟨h.id, h.kind, h.source, h.sink, h.priority, h.ttl, h.permission_level,
    h.commstatus, h.request_id, by rw [htok, h.token], by rw [htp, h.traceparent], h.encoding⟩

end UpWireProtobufCore
