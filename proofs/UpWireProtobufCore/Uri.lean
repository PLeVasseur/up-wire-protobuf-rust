-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Codec

/-!
# `UUri` protobuf codec (`uri.rs`), `up-core::uri` primitives, and `ProtobufUUriCodec`

Refines `encode_uuri`, `decode_uuri` (both `UriDescriptor::Current` and
`UriDescriptor::PackedAdapter`), `UriDescriptor::{is_known_numeric_field, numeric_limit}`,
`ProtobufUUriCodec`, and the extracted `up_core::uri::{AuthorityName, EntityId, UUri}` items
directly against pinned `up-spec-lean4` `v0.12.1`
(`UPProtocol.Spec.Basics.UUri` and `UPProtocol.Spec.Wires.Protobuf`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-! ## `up-core::uri` primitives and `UUriRel` -/

theorem max_authority_len_val : up_core.uri.MAX_AUTHORITY_LEN.val = 128 := by
  unfold up_core.uri.MAX_AUTHORITY_LEN; rfl

theorem byte_or_spec (bs : Slice U8) (index : Usize) (fallback : U8) :
    up_core.uri.byte_or bs index fallback ⦃ r =>
      r = if h : index.val < bs.length then bs.val[index.val]'h else fallback ⦄ := by
  unfold up_core.uri.byte_or
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  by_cases h : index.val < bs.length
  · have h' : index.val < bs.val.length := by simpa [Slice.length] using h
    rw [List.getElem?_eq_getElem h']; simp [h]
  · have h' : bs.val.length ≤ index.val := by simp only [Slice.length] at h; omega
    rw [List.getElem?_eq_none h']; simp [h]

theorem write_byte_spec {N : Usize} (buf : Array U8 N) (index : Usize) (value : U8) :
    up_core.uri.write_byte buf index value ⦃ r =>
      if index.val < N.val then
        r.1 = true ∧ r.2.val = buf.val.set index.val value
      else
        r.1 = false ∧ r.2 = buf ⦄ := by
  unfold up_core.uri.write_byte
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair,
    core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq]
  have hlen : (Array.to_slice buf).val.length = N.val := by simp [Array.to_slice]
  by_cases h : index.val < N.val
  · have hl : index.val < (Array.to_slice buf).val.length := by omega
    rw [List.getElem?_eq_getElem hl]
    simp only [h, ↓reduceIte, WP.spec_ok, true_and]
    have hset_len : ((Array.to_slice buf).set_opt index (some value)).val.length = N.val := by
      simp [Slice.set_opt_val_eq, set_opt_some, Array.to_slice]
    rw [Array.from_slice_val _ _ hset_len]
    simp [Slice.set_opt_val_eq, set_opt_some, Array.to_slice]
  · have hl : (Array.to_slice buf).val.length ≤ index.val := by omega
    rw [List.getElem?_eq_none hl]
    simp only [h, ↓reduceIte, WP.spec_ok, true_and]
    apply (Array.eq_iff _ _).mpr
    have hset_len : ((Array.to_slice buf).set_opt index none).val.length = N.val := by
      simp [Slice.set_opt, set_opt_none, Array.to_slice]
    rw [Array.from_slice_val _ _ hset_len]
    simp [Slice.set_opt, set_opt_none, Array.to_slice]

theorem up_core_is_utf8_cont_eq (b : U8) :
    up_core.uri.authority.is_utf8_cont b = message.is_utf8_continuation b := rfl

theorem up_core_is_utf8_cont_spec (b : U8) :
    up_core.uri.authority.is_utf8_cont b ⦃ r => r = (toUInt8 b).isUTF8ContinuationByte ⦄ :=
  is_utf8_continuation_spec b

private theorem cast_u8_u32_eq_from (x : U8) :
    UScalar.cast .U32 x = core.convert.num.FromU32U8.from x := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, core.convert.num.FromU32U8.from_val_eq]
  have hx : x.val < 2 ^ 8 := by have := x.hBounds; simpa [u8_size] using this
  exact Nat.mod_eq_of_lt (by rw [UScalarTy.U32_numBits_eq]; omega)

private theorem up_core_utf8_body_eq (bs : Slice U8) (stop idx : Usize) :
    up_core.uri.authority.is_valid_utf8_range_loop.body bs stop idx =
      message.is_valid_utf8_range_loop.body bs stop idx := by
  unfold up_core.uri.authority.is_valid_utf8_range_loop.body message.is_valid_utf8_range_loop.body
  simp only [up_core_is_utf8_cont_eq, cast_u8_u32_eq_from]

private theorem up_core_utf8_loop_eq (bs : Slice U8) (stop idx : Usize) :
    up_core.uri.authority.is_valid_utf8_range_loop bs stop idx =
      message.is_valid_utf8_range_loop bs stop idx := by
  unfold up_core.uri.authority.is_valid_utf8_range_loop message.is_valid_utf8_range_loop
  simp only [up_core_utf8_body_eq]

theorem up_core_utf8_range_eq (bs : Slice U8) (start stop : Usize) :
    up_core.uri.authority.is_valid_utf8_range bs start stop =
      message.is_valid_utf8_range bs start stop := by
  unfold up_core.uri.authority.is_valid_utf8_range message.is_valid_utf8_range
  simp only [up_core_utf8_loop_eq]

theorem up_core_is_valid_utf8_range_spec (bs : Slice U8) (start stop : Usize) :
    up_core.uri.authority.is_valid_utf8_range bs start stop ⦃ r =>
      r = (decide (start.val ≤ stop.val ∧ stop.val ≤ bs.length) &&
        (Protobuf.string? (absRange bs start.val stop.val)).isSome) ⦄ := by
  rw [up_core_utf8_range_eq]
  by_cases hb : start.val ≤ stop.val ∧ stop.val ≤ bs.length
  · obtain ⟨r, h, hr⟩ := ok_of_spec (utf8_range_spec bs start stop hb.1 hb.2)
    rw [h, WP.spec_ok]; simp [hb, hr]
  · obtain ⟨r, h, hr⟩ := ok_of_spec (is_valid_utf8_range_spec bs start stop)
    rw [h, WP.spec_ok]
    have hrf : r = false := by
      cases r with
      | false => rfl
      | true => exact absurd ⟨(hr.mp rfl).1, (hr.mp rfl).2.1⟩ hb
    simp [hrf, hb]

theorem up_core_is_valid_utf8_spec (bs : Slice U8) :
    up_core.uri.authority.is_valid_utf8 bs ⦃ r =>
      r = (Protobuf.string? (absBytes bs)).isSome ⦄ := by
  unfold up_core.uri.authority.is_valid_utf8
  have hsl : (Slice.len bs).val = bs.length := by simp [Slice.len, Slice.length]
  step with up_core_is_valid_utf8_range_spec bs 0#usize (Slice.len bs) as ⟨r, hr⟩
  rw [hr, hsl]
  simp [absRange_full]

private theorem copy_authority_range_loop_unfold
    (bs : Slice U8) (start span_len : Usize) (buf : Array U8 128#usize) (idx : Usize) (copied : Bool) :
    up_core.uri.authority.copy_authority_range_loop bs start span_len buf idx copied =
      (do let r ← up_core.uri.authority.copy_authority_range_loop.body bs start span_len buf idx copied
          match r with
          | ControlFlow.cont (buf', idx', copied') =>
            up_core.uri.authority.copy_authority_range_loop bs start span_len buf' idx' copied'
          | ControlFlow.done o => ok o) := by
  rw [up_core.uri.authority.copy_authority_range_loop, loop.eq_1]
  congr 1; funext r; rcases r with ⟨buf', idx', copied'⟩ | o <;> rfl

private theorem copy_authority_range_loop_spec
    (bs : Slice U8) (start span_len : Usize)
    (hlen128 : span_len.val ≤ 128) (hsl : start.val + span_len.val ≤ bs.length) :
    ∀ (t : Nat) (buf : Array U8 128#usize) (idx : Usize),
      span_len.val - idx.val = t → (hil : idx.val ≤ span_len.val) →
      (∀ k (hk : k < idx.val), buf.val[k]'(by have := buf.property; scalar_tac) =
        bs.val[start.val + k]'(by simp only [Slice.length] at hsl; omega)) →
      up_core.uri.authority.copy_authority_range_loop bs start span_len buf idx true ⦃ res =>
        res.2 = true ∧
        ∀ k (hk : k < span_len.val), res.1.val[k]'(by have := res.1.property; scalar_tac) =
          bs.val[start.val + k]'(by simp only [Slice.length] at hsl; omega) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro buf idx ht hil hinv
  have hmax : bs.length ≤ Usize.max := slice_len_le_max bs
  rw [copy_authority_range_loop_unfold]
  by_cases hilt : idx.val < span_len.val
  · have hilt' : idx < span_len := by scalar_tac
    have hsi : (core.num.Usize.wrapping_add start idx).val = start.val + idx.val :=
      usize_wadd start idx (by omega)
    have hbl : (core.num.Usize.wrapping_add start idx).val < bs.length := by omega
    obtain ⟨cur, hcur_eq, hcur⟩ := ok_of_spec (byte_or_spec bs (core.num.Usize.wrapping_add start idx) 0#u8)
    simp only [hbl, ↓reduceDIte] at hcur
    obtain ⟨⟨wrote, buf1⟩, hwb_eq, hwb⟩ := ok_of_spec (write_byte_spec buf idx cur)
    have h128 : idx.val < (128#usize).val := by change idx.val < 128; omega
    rw [ite_eq_left h128] at hwb
    obtain ⟨hwrote, hbuf1⟩ := hwb
    dsimp only at hwrote hbuf1
    subst hwrote
    have hbody : up_core.uri.authority.copy_authority_range_loop.body bs start span_len buf idx true =
        ok (ControlFlow.cont (buf1, core.num.Usize.wrapping_add idx 1#usize, true)) := by
      unfold up_core.uri.authority.copy_authority_range_loop.body
      rw [ite_eq_left hilt', ite_eq_left rfl, lift, bind_ok, hcur_eq, bind_ok, hwb_eq, bind_ok]
      change (do let copied1 ← ok true
                 let idx1 ← ok (core.num.Usize.wrapping_add idx 1#usize)
                 ok (ControlFlow.cont (buf1, idx1, copied1))) = _
      exact (bind_ok _ _).trans (bind_ok _ _)
    rw [hbody, bind_ok]
    dsimp only
    set idx1 := core.num.Usize.wrapping_add idx 1#usize
    have hi1 : idx1.val = idx.val + 1 :=
      usize_wadd idx 1#usize (by have := slice_len_le_max bs; simp; omega)
    have hinv1 : ∀ k (hk : k < idx1.val), buf1.val[k]'(by have := buf1.property; scalar_tac) =
        bs.val[start.val + k]'(by simp only [Slice.length] at hsl; omega) := by
      intro k hk
      simp only [hbuf1, List.getElem_set]
      by_cases hkeq : idx.val = k
      · subst hkeq
        simp only [↓reduceIte, hcur]
        congr 1
      · simp only [hkeq, ↓reduceIte]; exact hinv k (by omega)
    exact ih (span_len.val - idx1.val) (by omega) buf1 idx1 rfl (by omega) hinv1
  · have hilt' : ¬ idx < span_len := by scalar_tac
    unfold up_core.uri.authority.copy_authority_range_loop.body
    simp only [hilt', ↓reduceIte, bind_ok, WP.spec_ok]
    exact ⟨trivial, fun k hk => hinv k (by omega)⟩

theorem usize_to_u32_spec (n : Usize) :
    up_core.platform.usize_to_u32 n ⦃ o =>
      o.map (·.val) = if n.val ≤ 4294967295 then some n.val else none ⦄ := by
  unfold up_core.platform.usize_to_u32
  by_cases h : n.val ≤ 4294967295
  · have hle : n ≤ 4294967295#usize := by scalar_tac
    simp only [hle, ↓reduceIte, lift, bind_ok, WP.spec_ok, Option.map_some, h]
    congr 1
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  · have hle : ¬ n ≤ 4294967295#usize := by scalar_tac
    simp only [hle, ↓reduceIte, WP.spec_ok, Option.map_none, h]

theorem u32_le_bytes_all_parts (v : U32) :
    ∃ b0 b1 b2 b3,
      (core.num.U32.to_le_bytes v).val = [b0, b1, b2, b3] ∧
      b0.val = v.val % 256 ∧ b1.val = (v.val / 256) % 256 ∧
      b2.val = (v.val / 65536) % 256 ∧ b3.val = (v.val / 16777216) % 256 := by
  have hlit := u32_to_le_bytes_little v
  have hlen : (core.num.U32.to_le_bytes v).val.length = 4 := by simp
  rcases hbytes : (core.num.U32.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;> simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, e2, e3, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n he
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat he
    simp only [UInt8.toNat_ofNat'] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    simpa using ht
  refine ⟨b0, b1, b2, b3, rfl, hbv b0 v.val e0, hbv b1 (v.val / 256) e1, ?_, ?_⟩
  · have h := hbv b2 (v.val / 256 / 256) e2
    rwa [Nat.div_div_eq_div_mul] at h
  · have h := hbv b3 (v.val / 256 / 256 / 256) e3
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at h

theorem copy_authority_range_spec (bs : Slice U8) (start stop : Usize) :
    up_core.uri.authority.copy_authority_range bs start stop ⦃ r =>
      if start.val > stop.val ∨ stop.val > bs.length then
        r = .Err .InvalidSyntax
      else if stop.val - start.val > 128 then
        r = .Err .AuthorityTooLong
      else
        ∃ a, r = .Ok a ∧ a.byte_len.val = stop.val - start.val ∧
          (absArr a.octets).take a.byte_len.val = absRange bs start.val stop.val ⦄ := by
  unfold up_core.uri.authority.copy_authority_range
  by_cases h1 : start.val > stop.val
  · have h1' : start > stop := by scalar_tac
    simp only [h1', ↓reduceIte, WP.spec_ok, h1, true_or]
  · have h1' : ¬ start > stop := by scalar_tac
    simp only [h1', ↓reduceIte]
    by_cases h2 : stop.val > bs.length
    · have h2' : stop > Slice.len bs := by scalar_tac
      simp only [h2', ↓reduceIte, WP.spec_ok, h2, or_true]
    · have h2' : ¬ stop > Slice.len bs := by scalar_tac
      simp only [h2', ↓reduceIte, lift, bind_ok]
      have hss : start.val ≤ stop.val := by omega
      have hsl : stop.val ≤ bs.length := by omega
      set span_len := core.num.Usize.wrapping_sub stop start
      have hlen : span_len.val = stop.val - start.val := wrapping_sub_usize_val stop start hss
      by_cases h3 : stop.val - start.val > 128
      · have h3' : span_len > up_core.uri.MAX_AUTHORITY_LEN := by
          change span_len.val > up_core.uri.MAX_AUTHORITY_LEN.val
          rw [max_authority_len_val]; omega
        simp only [h3', ↓reduceIte, WP.spec_ok, h1, h2, or_self, h3]
      · have h3' : ¬ span_len > up_core.uri.MAX_AUTHORITY_LEN := by
          change ¬ span_len.val > up_core.uri.MAX_AUTHORITY_LEN.val
          rw [max_authority_len_val]; omega
        simp only [h3', ↓reduceIte]
        have hloop := copy_authority_range_loop_spec bs start span_len (by omega) (by omega)
          span_len.val (Array.repeat 128#usize 0#u8) 0#usize (by simp) (by simp)
          (by intro k hk; simp at hk)
        step with hloop as ⟨buf1, copied, hcop, hbytes⟩
        subst hcop
        simp only [ite_true]
        step with usize_to_u32_spec span_len as ⟨o_u32, ho_u32⟩
        rw [ite_eq_left (show span_len.val ≤ 4294967295 by omega)] at ho_u32
        cases o_u32 with
        | none => simp at ho_u32
        | some len32 =>
          simp only [Option.map_some, Option.some.injEq] at ho_u32
          obtain ⟨b0, b1, b2, b3, hle_bytes, hb0, _, _, _⟩ := u32_le_bytes_all_parts len32
          have hb0_val : b0.val = span_len.val := by
            rw [hb0, ho_u32, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
          have hbuf1_len : buf1.val.length = 128 := by simp
          simp only [bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
            hle_bytes, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, WP.spec_ok,
            h1, h2, or_self, h3, ↓reduceIte]
          refine ⟨{ octets := buf1, byte_len := b0 }, rfl, by
            dsimp only; omega, ?_⟩
          apply List.ext_getElem
          · simp only [List.length_take, absArr, List.length_map, hbuf1_len, hb0_val,
              absRange_length bs start.val stop.val hss hsl]
            omega
          · intro k hk1 hk2
            have hklt : k < span_len.val := by
              simp only [List.length_take, absArr, List.length_map, hbuf1_len, hb0_val] at hk1
              omega
            simp only [List.getElem_take, absArr, List.getElem_map]
            have hget := hbytes k hklt
            have har := absRange_getElem bs start.val stop.val k (by omega) hsl
            rw [hget]
            exact har.symm

theorem authority_empty_spec :
    up_core.uri.authority.AuthorityName.impl.empty ⦃ a =>
      a.byte_len.val = 0 ∧ (absArr a.octets).take a.byte_len.val = [] ⦄ := by
  unfold up_core.uri.authority.AuthorityName.impl.empty
  simp [WP.spec_ok]

theorem authority_from_utf8_bytes_spec (bs : Slice U8) :
    up_core.uri.authority.AuthorityName.impl.from_utf8_bytes bs ⦃ r =>
      match Protobuf.string? (absBytes bs) with
      | none => r = .Err .InvalidUtf8
      | some s =>
        if bs.length ≤ 128 then
          ∃ a, r = .Ok a ∧ a.byte_len.val = bs.length ∧
            (absArr a.octets).take a.byte_len.val = s.toUTF8.toList
        else r = .Err .AuthorityTooLong ⦄ := by
  unfold up_core.uri.authority.AuthorityName.impl.from_utf8_bytes
  step with up_core_is_valid_utf8_spec bs as ⟨bv, hbv⟩
  cases hutf : Protobuf.string? (absBytes bs) with
  | none =>
    rw [hutf] at hbv
    simp [hbv]
  | some s =>
    rw [hutf] at hbv
    simp only [Option.isSome_some] at hbv
    simp only [hbv, ↓reduceIte]
    have hsl : (Slice.len bs).val = bs.length := by simp [Slice.len, Slice.length]
    by_cases hgt : bs.length > 128
    · have hgt' : Slice.len bs > up_core.uri.MAX_AUTHORITY_LEN := by
        change (Slice.len bs).val > up_core.uri.MAX_AUTHORITY_LEN.val
        rw [hsl, max_authority_len_val]; omega
      simp [hgt', show ¬ bs.length ≤ 128 by omega]
    · have hgt' : ¬ Slice.len bs > up_core.uri.MAX_AUTHORITY_LEN := by
        change ¬ (Slice.len bs).val > up_core.uri.MAX_AUTHORITY_LEN.val
        rw [hsl, max_authority_len_val]; omega
      simp only [hgt', ↓reduceIte]
      step with copy_authority_range_spec bs 0#usize (Slice.len bs) as ⟨rc, hrc⟩
      rw [hsl, absRange_full] at hrc
      simp only [show ¬ 0 > bs.length by omega, show ¬ bs.length > bs.length by omega,
        or_self, ↓reduceIte, Nat.sub_zero, hgt] at hrc
      obtain ⟨a, hra, halen, hab⟩ := hrc
      have hsbytes : s.toUTF8.toList = absBytes bs := string?_toUTF8 hutf
      simp only [show bs.length ≤ 128 by omega, ↓reduceIte]
      exact ⟨a, hra, halen, by rw [hab, hsbytes]⟩

theorem authority_as_bytes_spec (a : up_core.uri.AuthorityName) :
    up_core.uri.authority.AuthorityName.impl.as_bytes a ⦃ r =>
      if a.byte_len.val ≤ 128 then
        absBytes r = (absArr a.octets).take a.byte_len.val ∧ r.length = a.byte_len.val
      else absBytes r = [] ⦄ := by
  unfold up_core.uri.authority.AuthorityName.impl.as_bytes
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hcast : (UScalar.cast .Usize a.byte_len).val = a.byte_len.val := by
    rw [UScalar.cast_val_eq]
    have ha : a.byte_len.val < 2 ^ 8 := by have := a.byte_len.hBounds; simpa [u8_size] using this
    have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      have := usize_size_ge; rwa [UScalar.size_def] at this
    exact Nat.mod_eq_of_lt (by omega)
  have hlen : (Array.to_slice a.octets).val.length = 128 := by simp [Array.to_slice]
  have haoct : a.octets.val.length = 128 := by simp
  by_cases hle : a.byte_len.val ≤ 128
  · have hcond : (UScalar.cast .Usize a.byte_len).val ≤ (Array.to_slice a.octets).val.length := by omega
    simp only [hcond, ↓reduceIte, bind_ok, WP.spec_ok, hle]
    refine ⟨?_, ?_⟩
    · simp only [absBytes, absArr, Array.to_slice, Slice.from_val, List.slice, List.drop_zero,
        Nat.sub_zero, hcast, List.map_take]
    · simp only [Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
        List.length_take, hcast, Array.to_slice, haoct]
      omega
  · have hcond : ¬ (UScalar.cast .Usize a.byte_len).val ≤ (Array.to_slice a.octets).val.length := by omega
    simp only [hcond, ↓reduceIte, bind_ok, WP.spec_ok, hle]
    simp [absBytes, Array.to_slice, Std.Array.empty]

theorem entity_id_from_packed_spec (packed : U32) :
    up_core.uri.EntityId.impl.from_packed packed ⦃ e => e.packed = packed ⦄ := by
  simp [up_core.uri.EntityId.impl.from_packed]

theorem entity_id_from_parts_spec (type_id instance_id : U16) :
    up_core.uri.EntityId.impl.from_parts type_id instance_id ⦃ e =>
      e.packed.val = type_id.val + 65536 * instance_id.val ∧
      e.packed.val % 65536 = type_id.val ∧
      e.packed.val / 65536 = instance_id.val ⦄ := by
  unfold up_core.uri.EntityId.impl.from_parts
  simp only [lift, bind_ok, WP.spec_ok]
  have ht : type_id.val < 65536 := by have := type_id.hBounds; simpa [u16_size] using this
  have hi : instance_id.val < 65536 := by have := instance_id.hBounds; simpa [u16_size] using this
  have hct : (UScalar.cast .U32 type_id).val = type_id.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hci : (UScalar.cast .U32 instance_id).val = instance_id.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hshl : (core.num.U32.wrapping_shl (UScalar.cast .U32 instance_id) 16#u32).val =
      65536 * instance_id.val := by
    simp only [core.num.U32.wrapping_shl, UScalar.wrapping_shl, UScalar.val]
    change ((UScalar.cast .U32 instance_id).val <<< 16) % 2 ^ 32 = 65536 * instance_id.val
    rw [hci, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hval : ((core.num.U32.wrapping_shl (UScalar.cast .U32 instance_id) 16#u32) |||
      (UScalar.cast .U32 type_id)).val = type_id.val + 65536 * instance_id.val := by
    rw [UScalar.val_or, hshl, hct]
    have hmul : 65536 * instance_id.val = 2 ^ 16 * instance_id.val := by omega
    rw [hmul, ← Nat.two_pow_add_eq_or_of_lt (i := 16) ht]
    omega
  exact ⟨hval, by omega, by omega⟩

theorem entity_id_type_id_spec (e : up_core.uri.EntityId) :
    up_core.uri.EntityId.impl.type_id e ⦃ r => r.val = e.packed.val % 65536 ⦄ := by
  unfold up_core.uri.EntityId.impl.type_id
  simp only [lift, bind_ok, WP.spec_ok, UScalar.cast_val_eq, UScalarTy.U16_numBits_eq]
  have hand : (e.packed &&& 65535#u32).val = e.packed.val % 65536 := by
    rw [UScalar.val_and, show (65535#u32).val = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [hand]
  exact Nat.mod_eq_of_lt (by omega)

theorem entity_id_instance_id_spec (e : up_core.uri.EntityId) :
    up_core.uri.EntityId.impl.instance_id e ⦃ r => r.val = e.packed.val / 65536 ⦄ := by
  obtain ⟨b0, b1, b2, b3, hbytes, _, _, hb2, hb3⟩ := u32_le_bytes_all_parts e.packed
  have hlt : e.packed.val < 2 ^ 32 := by have := e.packed.hBounds; simpa [u32_size] using this
  simp only [up_core.uri.EntityId.impl.instance_id, lift, bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, hbytes, show (2#usize).val = 2 from rfl,
    show (3#usize).val = 3 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero, WP.spec_ok]
  have hval : (core.num.U16.from_le_bytes (Array.make 2#usize [b2, b3])).val =
      b2.val + 256 * b3.val := by
    simp only [core.num.U16.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    have hmap : (Array.make 2#usize [b2, b3]).val.map U8.bv = [b2.bv, b3.bv] := rfl
    rw [hmap, fromLEBytes_toNat]
    simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rw [hval, hb2, hb3]; omega

/-- Refinement relation between a Rust `up_core::UUri` and a spec `UPProtocol.Basics.UUri`. -/
structure UUriRel (u : up_core.uri.UUri) (s : UUri) : Prop where
  auth_bounds : u.authority_field.byte_len.val ≤ 128
  auth_bytes : (absArr u.authority_field.octets).take u.authority_field.byte_len.val =
    s.authorityName.toUTF8.toList
  type_id : u.entity_field.packed.val % 65536 = s.typeId.val
  instance_id : u.entity_field.packed.val / 65536 = s.instanceId.val
  major : u.major_field.val = s.major.val
  resource_id : u.resource_field.val = s.resourceId.val

theorem uuri_from_packed_fields_spec (a : up_core.uri.AuthorityName) (e : up_core.uri.EntityId)
    (m : U8) (r : U16) :
    up_core.uri.UUri.impl.from_packed_fields a e m r ⦃ u =>
      u.authority_field = a ∧ u.entity_field = e ∧ u.major_field = m ∧ u.resource_field = r ⦄ := by
  simp [up_core.uri.UUri.impl.from_packed_fields]

theorem uuri_authority_bytes_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    up_core.uri.UUri.impl.authority_bytes u ⦃ r =>
      absBytes r = s.authorityName.toUTF8.toList ∧ r.length ≤ 128 ⦄ := by
  unfold up_core.uri.UUri.impl.authority_bytes
  step with authority_as_bytes_spec u.authority_field as ⟨r, hr⟩
  simp only [h.auth_bounds, ↓reduceIte] at hr
  exact ⟨by rw [hr.1, h.auth_bytes], by rw [hr.2]; exact h.auth_bounds⟩

theorem uuri_type_id_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    up_core.uri.UUri.impl.uentity_type_id u ⦃ r => r.val = s.typeId.val ⦄ := by
  unfold up_core.uri.UUri.impl.uentity_type_id
  step with entity_id_type_id_spec u.entity_field as ⟨r, hr⟩
  rw [hr, h.type_id]

theorem uuri_instance_id_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    up_core.uri.UUri.impl.uentity_instance_id u ⦃ r => r.val = s.instanceId.val ⦄ := by
  unfold up_core.uri.UUri.impl.uentity_instance_id
  step with entity_id_instance_id_spec u.entity_field as ⟨r, hr⟩
  rw [hr, h.instance_id]

theorem uuri_major_version_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    up_core.uri.UUri.impl.uentity_major_version u ⦃ r => r.val = s.major.val ⦄ := by
  simp [up_core.uri.UUri.impl.uentity_major_version, h.major]

theorem uuri_resource_id_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    up_core.uri.UUri.impl.resource_id u ⦃ r => r.val = s.resourceId.val ⦄ := by
  simp [up_core.uri.UUri.impl.resource_id, h.resource_id]

/-! ## `UriDescriptor`, field keys, and narrowing helpers (`uri.rs`) -/

/-- Spec `Protobuf.Descriptor` denoted by a Rust `UriDescriptor`. -/
def absDesc : uri.UriDescriptor → Protobuf.Descriptor
  | .Current => .current
  | .PackedAdapter => .packedAdapter

instance instDecidableEqDescriptor : DecidableEq Protobuf.Descriptor
  | .current, .current => isTrue rfl
  | .packedAdapter, .packedAdapter => isTrue rfl
  | .current, .packedAdapter => isFalse (fun h => by cases h)
  | .packedAdapter, .current => isFalse (fun h => by cases h)

theorem uri_descriptor_clone_spec (d : uri.UriDescriptor) :
    uri.UriDescriptor.Insts.CoreCloneClone.clone d ⦃ r => r = d ⦄ := by
  simp [uri.UriDescriptor.Insts.CoreCloneClone.clone]

theorem uri_descriptor_eq_spec (a b : uri.UriDescriptor) :
    uri.UriDescriptor.Insts.CoreCmpPartialEqUriDescriptor.eq a b ⦃ r =>
      r = decide (absDesc a = absDesc b) ⦄ := by
  cases a <;> cases b <;>
    simp [uri.UriDescriptor.Insts.CoreCmpPartialEqUriDescriptor.eq, absDesc]

theorem uri_fields_clone_spec (f : uri.UriFields) :
    uri.UriFields.Insts.CoreCloneClone.clone f ⦃ r => r = f ⦄ := by
  simp [uri.UriFields.Insts.CoreCloneClone.clone]

theorem is_known_numeric_field_spec (d : uri.UriDescriptor) (f : U32) :
    uri.UriDescriptor.impl.is_known_numeric_field d f ⦃ b =>
      b = Protobuf.knownUriNumeric (some (absDesc d)) f.val ⦄ := by
  unfold uri.UriDescriptor.impl.is_known_numeric_field Protobuf.knownUriNumeric
  cases d <;> simp only [absDesc]
  · by_cases h2 : f = 2#u32
    · subst h2; simp
    · have h2v : f.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
      by_cases h3 : f = 3#u32
      · subst h3; simp
      · have h3v : f.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
        by_cases h4 : f = 4#u32
        · subst h4; simp
        · have h4v : f.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
          by_cases h5 : f = 5#u32
          · subst h5; simp
          · have h5v : f.val ≠ 5 := fun h => h5 (UScalar.eq_of_val_eq h)
            simp [h2, h3, h4, h5, h2v, h3v, h4v, h5v]
  · by_cases h2 : f = 2#u32
    · subst h2; simp
    · have h2v : f.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
      by_cases h3 : f = 3#u32
      · subst h3; simp
      · have h3v : f.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
        by_cases h4 : f = 4#u32
        · subst h4; simp
        · have h4v : f.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
          simp [h2, h3, h4, h2v, h3v, h4v]

theorem numeric_limit_spec (d : uri.UriDescriptor) (f : U32) :
    uri.UriDescriptor.impl.numeric_limit d f ⦃ n =>
      n.val = Protobuf.limit (absDesc d) (f.val * 8) ⦄ := by
  unfold uri.UriDescriptor.impl.numeric_limit
  cases d <;> simp only [absDesc]
  · by_cases h2 : f = 2#u32
    · subst h2; simp [Protobuf.limit]
    · have h2v : f.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
      by_cases h3 : f = 3#u32
      · subst h3; simp [Protobuf.limit]
      · have h3v : f.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
        by_cases h5 : f = 5#u32
        · subst h5; simp [Protobuf.limit]
        · have h5v : f.val ≠ 5 := fun h => h5 (UScalar.eq_of_val_eq h)
          by_cases h4 : f = 4#u32
          · subst h4; simp [Protobuf.limit]
          · have h4v : f.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
            simp only [h2, h3, h4, h5, ↓reduceIte, WP.spec_ok]
            have hne16 : f.val * 8 ≠ 16 := by omega
            have hne24 : f.val * 8 ≠ 24 := by omega
            have hne32 : f.val * 8 ≠ 32 := by omega
            have hne40 : f.val * 8 ≠ 40 := by omega
            unfold Protobuf.limit
            split <;> simp_all
  · by_cases h2 : f = 2#u32
    · subst h2; simp [Protobuf.limit]
    · have h2v : f.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
      by_cases h3 : f = 3#u32
      · subst h3; simp [Protobuf.limit]
      · have h3v : f.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
        by_cases h4 : f = 4#u32
        · subst h4; simp [Protobuf.limit]
        · have h4v : f.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
          simp only [h2, h3, h4, ↓reduceIte, WP.spec_ok]
          have hne16 : f.val * 8 ≠ 16 := by omega
          have hne24 : f.val * 8 ≠ 24 := by omega
          have hne32 : f.val * 8 ≠ 32 := by omega
          unfold Protobuf.limit
          split <;> simp_all

private theorem u32_le_bytes_parts (v : U32) :
    ∃ b0 b1 b2 b3,
      (core.num.U32.to_le_bytes v).val = [b0, b1, b2, b3] ∧
      b0.val = v.val % 256 ∧ b1.val = (v.val / 256) % 256 := by
  have hlit := u32_to_le_bytes_little v
  have hlen : (core.num.U32.to_le_bytes v).val.length = 4 := by simp
  rcases hbytes : (core.num.U32.to_le_bytes v).val with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;> simp [hbytes] at hlen
  rw [hbytes] at hlit
  simp only [List.map_cons, Protobuf.little, List.cons.injEq] at hlit
  obtain ⟨e0, e1, _⟩ := hlit
  have hbv : ∀ (b : U8) (n : Nat), UInt8.ofNat b.val = UInt8.ofNat n → b.val = n % 256 := by
    intro b n he
    have hb := b.hBounds
    have ht := congrArg UInt8.toNat he
    simp only [UInt8.toNat_ofNat'] at ht
    rw [Nat.mod_eq_of_lt (by simpa [u8_size] using hb)] at ht
    simpa using ht
  exact ⟨b0, b1, b2, b3, rfl, hbv b0 v.val e0, hbv b1 (v.val / 256) e1⟩

theorem low_u8_of_u32_spec (v : U32) :
    uri.low_u8_of_u32 v ⦃ r => r.val = v.val % 256 ⦄ := by
  obtain ⟨b0, b1, b2, b3, hbytes, hb0, _⟩ := u32_le_bytes_parts v
  simp [uri.low_u8_of_u32, lift, Array.index_usize, Array.getElem?_Usize_eq, hbytes, hb0]

theorem low_u16_spec (v : U32) :
    uri.low_u16 v ⦃ r => r.val = v.val % 65536 ⦄ := by
  obtain ⟨b0, b1, b2, b3, hbytes, hb0, hb1⟩ := u32_le_bytes_parts v
  simp only [uri.low_u16, lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hbytes,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, WP.spec_ok]
  have hval : (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])).val =
      b0.val + 256 * b1.val := by
    simp only [core.num.U16.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    have hmap : (Array.make 2#usize [b0, b1]).val.map U8.bv = [b0.bv, b1.bv] := rfl
    rw [hmap, fromLEBytes_toNat]
    simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rw [hval, hb0, hb1]; omega

theorem authority_key_eq : uri.AUTHORITY_KEY = 10#u8 := by unfold uri.AUTHORITY_KEY; rfl
theorem type_id_key_eq : uri.TYPE_ID_KEY = 16#u8 := by unfold uri.TYPE_ID_KEY; rfl
theorem instance_id_key_eq : uri.INSTANCE_ID_KEY = 24#u8 := by unfold uri.INSTANCE_ID_KEY; rfl
theorem major_version_key_eq : uri.MAJOR_VERSION_KEY = 32#u8 := by unfold uri.MAJOR_VERSION_KEY; rfl
theorem resource_id_key_eq : uri.RESOURCE_ID_KEY = 40#u8 := by unfold uri.RESOURCE_ID_KEY; rfl
theorem max_uuri_len_eq : uri.MAX_UURI_LEN = 146#usize := by unfold uri.MAX_UURI_LEN; rfl

/-! ## Canonical `UUri` encoding (`encode_uuri`) -/

theorem scalar_len_spec (v : U64) (hv : v.val < 2 ^ 35) :
    uri.scalar_len v ⦃ n =>
      ∀ key : UInt8, n.val = (Protobuf.scalar key v.val).length ∧ n.val ≤ 6 ⦄ := by
  unfold uri.scalar_len
  by_cases h0 : v.val = 0
  · have h0' : v = 0#u64 := UScalar.eq_of_val_eq h0
    simp [h0', Protobuf.scalar]
  · have h0' : v ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
    simp only [h0', ↓reduceIte]
    step with write_varint_spec v as ⟨arr, sz, _, _, _, hsz10, hszlen⟩
    have hveq : varint 10 v.val = varint 5 v.val := varint_ten_eq_five v.val hv
    have hv5len : (varint 5 v.val).length ≤ 5 := by
      have : ∀ (f x : Nat), (varint f x).length ≤ f := by
        intro f; induction f with
        | zero => intro x; simp [varint]
        | succ f ih =>
          intro x; rw [varint]; split
          · simp
          · simp only [List.length_cons]; have := ih (x / 128); omega
      exact this 5 v.val
    have hw : (core.num.Usize.wrapping_add sz 1#usize).val = sz.val + 1 :=
      usize_wadd_small sz 1#usize (by simp; omega)
    intro key
    simp only [Protobuf.scalar, h0, ↓reduceIte, List.length_cons]
    rw [hw, hszlen, hveq]
    exact ⟨by omega, by omega⟩

theorem put_scalar_spec (out : Slice U8) (offset : Usize) (key : U8) (v : U64)
    (hoff : offset.val ≤ out.length) (hv : v.val < 2 ^ 35) :
    uri.put_scalar out offset key v ⦃ r =>
      Wrote out offset.val (Protobuf.scalar (UInt8.ofNat key.val) v.val) r ⦄ := by
  unfold uri.put_scalar
  by_cases h0 : v.val = 0
  · have h0' : v = 0#u64 := UScalar.eq_of_val_eq h0
    simp [h0', Protobuf.scalar, Wrote, hoff, Splice]
  · have h0' : v ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
    simp only [h0', ↓reduceIte, Protobuf.scalar, h0]
    step with put_byte_spec out offset key as ⟨o, out1, hr1⟩
    have e1 := emit_of_wrote hr1
    have hshape : UInt8.ofNat key.val :: varint 5 v.val = [UInt8.ofNat key.val] ++ varint 5 v.val := rfl
    rw [hshape]
    cases o with
    | none =>
      simp only [WP.spec_ok]
      simpa [Emit, Wrote] using emit_stop true (varint 5 v.val) e1
    | some next =>
      have hnext : next.val ≤ out1.length := by
        obtain ⟨hl, h1⟩ := hr1
        simp only at hl h1
        by_cases hc : offset.val + 1 ≤ out.length
        · rw [ite_eq_left (by simpa using hc)] at h1
          obtain ⟨⟨n, hn, hnv⟩, _⟩ := h1
          simp only [Option.some.injEq] at hn; subst hn; simp at hnv; omega
        · rw [ite_eq_right (by simpa using hc)] at h1; cases h1
      have hveq : varint 10 v.val = varint 5 v.val := varint_ten_eq_five v.val hv
      have hv2 := put_varint_spec out1 next v hnext
      rw [hveq] at hv2
      apply WP.spec_mono hv2
      intro r hr2
      simpa [Emit, Wrote] using emit_seq e1 (emit_of_wrote hr2)

private theorem varint5_len_128 (n : Nat) (h : n ≤ 128) : (varint 5 n).length ≤ 2 := by
  rw [varint]; split
  · simp
  · rw [varint]
    have hdiv : n / 128 < 128 := by omega
    simp [hdiv]

private theorem varint5_len_u16 (n : Nat) (h : n < 65536) : (varint 5 n).length ≤ 3 := by
  rw [varint]; split
  · simp
  · rw [varint]; split
    · simp
    · rw [varint]
      have hdiv : n / 128 / 128 < 128 := by omega
      simp [hdiv]

private theorem varint5_len_u8 (n : Nat) (h : n < 256) : (varint 5 n).length ≤ 2 := by
  rw [varint]; split
  · simp
  · rw [varint]
    have hdiv : n / 128 < 128 := by omega
    simp [hdiv]

theorem uri_length_le_146 (s : UUri) (hauth : s.authorityName.toUTF8.toList.length ≤ 128) :
    (Protobuf.uri s).length ≤ 146 := by
  unfold Protobuf.uri
  have hhost : (if s.authorityName = "" then [] else block 10 s.authorityName.toUTF8.toList).length ≤ 131 := by
    split
    · simp
    · simp only [Protobuf.block, List.length_cons, List.length_append]
      have hv := varint5_len_128 _ hauth
      omega
  have hsc16 : ∀ (tag : UInt8) (v : Id16), (Protobuf.scalar tag v.val).length ≤ 4 := by
    intro tag v
    unfold Protobuf.scalar
    split
    · simp
    · simp only [List.length_cons]; have := varint5_len_u16 v.val v.isLt; omega
  have hsc8 : ∀ (tag : UInt8) (v : Fin 256), (Protobuf.scalar tag v.val).length ≤ 3 := by
    intro tag v
    unfold Protobuf.scalar
    split
    · simp
    · simp only [List.length_cons]; have := varint5_len_u8 v.val v.isLt; omega
  have ht := hsc16 16 s.typeId
  have hi := hsc16 24 s.instanceId
  have hm := hsc8 32 s.major
  have hr := hsc16 40 s.resourceId
  simp only [List.length_append]
  omega

private theorem empty_toUTF8_toList : "".toUTF8.toList = [] := by
  rw [byteArray_toList_eq_data]; rfl

theorem max_uuri_len_spec :
    uri.MAX_UURI_LEN.val = 146 ∧
    (∀ s : UUri, s.authorityName.toUTF8.toList.length ≤ 128 → (Protobuf.uri s).length ≤ 146) ∧
    ∃ s : UUri, s.authorityName.toUTF8.toList.length ≤ 128 ∧ (Protobuf.uri s).length = 146 := by
  refine ⟨by rw [max_uuri_len_eq]; rfl, uri_length_le_146, ?_⟩
  let a8 : String := "aaaaaaaa"
  have ha8 : a8.toUTF8.toList.length = 8 := by
    rw [byteArray_toList_eq_data]; decide
  have hcat : ∀ x y : String, (x ++ y).toUTF8.toList.length =
      x.toUTF8.toList.length + y.toUTF8.toList.length := by
    intro x y
    have hsz : ∀ z : String, z.toUTF8.toList.length = z.utf8ByteSize := fun z => by
      simp only [byteArray_toList_eq_data, Array.length_toList]; rfl
    rw [hsz, hsz, hsz, String.utf8ByteSize_append]
  let a32 : String := a8 ++ a8 ++ a8 ++ a8
  let auth128 : String := a32 ++ a32 ++ a32 ++ a32
  have h128 : auth128.toUTF8.toList.length = 128 := by
    simp only [auth128, a32, hcat, ha8]
  have hne : auth128 ≠ "" := fun h => by
    rw [h, empty_toUTF8_toList] at h128; cases h128
  let s : UUri := ⟨auth128, ⟨65535, by decide⟩, ⟨65535, by decide⟩,
    ⟨255, by decide⟩, ⟨65535, by decide⟩⟩
  refine ⟨s, by change auth128.toUTF8.toList.length ≤ 128; omega, ?_⟩
  unfold Protobuf.uri
  simp only [s, hne, ↓reduceIte, Protobuf.block, Protobuf.scalar, List.length_append,
    List.length_cons, h128]
  decide

private theorem host_empty_iff (s : UUri) :
    s.authorityName.toUTF8.toList.length = 0 ↔ s.authorityName = "" := by
  constructor
  · intro h
    have hnil : s.authorityName.toUTF8.toList = [] := List.eq_nil_of_length_eq_zero h
    have hf := fromUTF8?_toUTF8_toList s.authorityName
    rw [hnil] at hf
    have he : String.fromUTF8? (toByteArray []) = some "" := by decide
    rw [he] at hf
    exact (Option.some.inj hf).symm
  · intro h; rw [h, empty_toUTF8_toList]; rfl

theorem encoded_uuri_len_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    uri.encoded_uuri_len u ⦃ o =>
      ∃ n, o = some n ∧ n.val = (Protobuf.uri s).length ∧ n.val ≤ 146 ⦄ := by
  unfold uri.encoded_uuri_len
  step with uuri_authority_bytes_spec u s h as ⟨host, hhost_bytes, hhost_len⟩
  have hauth_le : s.authorityName.toUTF8.toList.length ≤ 128 := by
    rw [← hhost_bytes, absBytes_length]; exact hhost_len
  have huri_le := uri_length_le_146 s hauth_le
  have finish : ∀ (hlen : Usize)
      (hhl : hlen.val = (if s.authorityName = "" then [] else block 10 s.authorityName.toUTF8.toList).length),
      (do
        let i ← up_core.uri.UUri.impl.uentity_type_id u
        let i1 ← lift (core.convert.num.FromU64U16.from i)
        let type_len ← uri.scalar_len i1
        let i2 ← up_core.uri.UUri.impl.uentity_instance_id u
        let i3 ← lift (core.convert.num.FromU64U16.from i2)
        let instance_len ← uri.scalar_len i3
        let i4 ← up_core.uri.UUri.impl.uentity_major_version u
        let i5 ← lift (core.convert.num.FromU64U8.from i4)
        let major_len ← uri.scalar_len i5
        let i6 ← up_core.uri.UUri.impl.resource_id u
        let i7 ← lift (core.convert.num.FromU64U16.from i6)
        let resource_len ← uri.scalar_len i7
        let i8 ← lift (core.num.Usize.wrapping_add hlen type_len)
        let i9 ← lift (core.num.Usize.wrapping_add i8 instance_len)
        let i10 ← lift (core.num.Usize.wrapping_add i9 major_len)
        let i11 ← lift (core.num.Usize.wrapping_add i10 resource_len)
        ok (some i11)) ⦃ o =>
          ∃ n, o = some n ∧ n.val = (Protobuf.uri s).length ∧ n.val ≤ 146 ⦄ := by
    intro hlen hhl
    step with uuri_type_id_spec u s h as ⟨t16, ht16⟩
    simp only [lift, bind_ok]
    have ht64 : (core.convert.num.FromU64U16.from t16).val = s.typeId.val := by
      rw [core.convert.num.FromU64U16.from_val_eq, ht16]
    step with scalar_len_spec (core.convert.num.FromU64U16.from t16) (by have := s.typeId.isLt; omega)
      as ⟨tlen, htlen⟩
    step with uuri_instance_id_spec u s h as ⟨i16, hi16⟩
    have hi64 : (core.convert.num.FromU64U16.from i16).val = s.instanceId.val := by
      rw [core.convert.num.FromU64U16.from_val_eq, hi16]
    step with scalar_len_spec (core.convert.num.FromU64U16.from i16) (by have := s.instanceId.isLt; omega)
      as ⟨ilen, hilen⟩
    step with uuri_major_version_spec u s h as ⟨m8, hm8⟩
    have hm64 : (core.convert.num.FromU64U8.from m8).val = s.major.val := by
      rw [core.convert.num.FromU64U8.from_val_eq, hm8]
    step with scalar_len_spec (core.convert.num.FromU64U8.from m8) (by have := s.major.isLt; omega)
      as ⟨mlen, hmlen⟩
    step with uuri_resource_id_spec u s h as ⟨r16, hr16⟩
    have hr64 : (core.convert.num.FromU64U16.from r16).val = s.resourceId.val := by
      rw [core.convert.num.FromU64U16.from_val_eq, hr16]
    step with scalar_len_spec (core.convert.num.FromU64U16.from r16) (by have := s.resourceId.isLt; omega)
      as ⟨rlen, hrlen⟩
    have htl := (htlen 16).1; rw [ht64] at htl
    have hil := (hilen 24).1; rw [hi64] at hil
    have hml := (hmlen 32).1; rw [hm64] at hml
    have hrl := (hrlen 40).1; rw [hr64] at hrl
    have htot : hlen.val + tlen.val + ilen.val + mlen.val + rlen.val = (Protobuf.uri s).length := by
      unfold Protobuf.uri; simp only [List.length_append, hhl, htl, hil, hml, hrl]
    have hw1 : (core.num.Usize.wrapping_add hlen tlen).val = hlen.val + tlen.val :=
      usize_wadd_small hlen tlen (by omega)
    have hw2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add hlen tlen) ilen).val =
        hlen.val + tlen.val + ilen.val := by
      rw [usize_wadd_small (core.num.Usize.wrapping_add hlen tlen) ilen (by rw [hw1]; omega), hw1]
    have hw3 : (core.num.Usize.wrapping_add
        (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add hlen tlen) ilen) mlen).val =
        hlen.val + tlen.val + ilen.val + mlen.val := by
      rw [usize_wadd_small (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add hlen tlen) ilen)
        mlen (by rw [hw2]; omega), hw2]
    have hw4 : (core.num.Usize.wrapping_add
        (core.num.Usize.wrapping_add
          (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add hlen tlen) ilen) mlen) rlen).val =
        hlen.val + tlen.val + ilen.val + mlen.val + rlen.val := by
      rw [usize_wadd_small
        (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add hlen tlen) ilen) mlen)
        rlen (by rw [hw3]; omega), hw3]
    exact ⟨_, rfl, by rw [hw4, htot], by rw [hw4, htot]; exact huri_le⟩
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases hempty : host.length = 0
  · have hauth0 : s.authorityName = "" :=
      (host_empty_iff s).mp (by rw [← hhost_bytes, absBytes_length]; exact hempty)
    simp only [hempty, decide_true, ↓reduceIte]
    exact finish 0#usize (by simp [hauth0])
  · have hauthne : s.authorityName ≠ "" := fun he =>
      hempty (by rw [← absBytes_length, hhost_bytes]; exact (host_empty_iff s).mpr he)
    simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with block_len_spec host as ⟨bl, hbl⟩
    cases bl with
    | none => omega
    | some len =>
      obtain ⟨h31, hlen⟩ := hbl
      have hbl_eq : len.val = (block 10 s.authorityName.toUTF8.toList).length := by
        rw [← hhost_bytes, block, List.length_append, List.length_cons, absBytes_length, hlen,
          varint_ten_eq_five _ (by omega)]
        omega
      exact finish len (by simp [hauthne, hbl_eq])

theorem write_uuri_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) (out : Slice U8) :
    uri.write_uuri u out ⦃ r => Emit true out 0 (Protobuf.uri s) r ⦄ := by
  unfold uri.write_uuri
  step with uuri_authority_bytes_spec u s h as ⟨host, hhost_bytes, hhost_len⟩
  have write_scalars : ∀ (out0 : Slice U8) (off0 : Usize) (prefix_bytes : Bytes)
      (he0 : Emit true out 0 prefix_bytes (some off0, out0)),
      (do
        let i ← up_core.uri.UUri.impl.uentity_type_id u
        let i1 ← lift (core.convert.num.FromU64U16.from i)
        let (o, out1) ← uri.put_scalar out0 off0 uri.TYPE_ID_KEY i1
        match o with
        | none => ok (none, out1)
        | some offset =>
          let i2 ← up_core.uri.UUri.impl.uentity_instance_id u
          let i3 ← lift (core.convert.num.FromU64U16.from i2)
          let (o1, out2) ← uri.put_scalar out1 offset uri.INSTANCE_ID_KEY i3
          match o1 with
          | none => ok (none, out2)
          | some offset1 =>
            let i4 ← up_core.uri.UUri.impl.uentity_major_version u
            let i5 ← lift (core.convert.num.FromU64U8.from i4)
            let (o2, out3) ← uri.put_scalar out2 offset1 uri.MAJOR_VERSION_KEY i5
            match o2 with
            | none => ok (none, out3)
            | some offset2 =>
              let i6 ← up_core.uri.UUri.impl.resource_id u
              let i7 ← lift (core.convert.num.FromU64U16.from i6)
              uri.put_scalar out3 offset2 uri.RESOURCE_ID_KEY i7) ⦃ r =>
        Emit true out 0
          (prefix_bytes ++ Protobuf.scalar 16 s.typeId.val ++ Protobuf.scalar 24 s.instanceId.val ++
            Protobuf.scalar 32 s.major.val ++ Protobuf.scalar 40 s.resourceId.val) r ⦄ := by
    intro out0 off0 prefix_bytes he0
    have emit_off_le : ∀ {c : Bytes} {off : Usize} {o1 : Slice U8},
        Emit true out 0 c (some off, o1) → off.val ≤ o1.length := by
      intro c off o1 he
      obtain ⟨hl, he⟩ := he
      dsimp only at hl he
      by_cases hf : 0 + c.length ≤ out.length
      · rw [ite_eq_left ⟨rfl, hf⟩] at he
        obtain ⟨⟨n, hn, hnv⟩, _⟩ := he
        simp only [Option.some.injEq] at hn; subst hn; omega
      · rw [ite_eq_right (by intro h'; exact hf h'.2)] at he; cases he
    step with uuri_type_id_spec u s h as ⟨t16, ht16⟩
    simp only [lift, bind_ok]
    have ht64 : (core.convert.num.FromU64U16.from t16).val = s.typeId.val := by
      rw [core.convert.num.FromU64U16.from_val_eq, ht16]
    have hps1 := put_scalar_spec out0 off0 uri.TYPE_ID_KEY (core.convert.num.FromU64U16.from t16)
      (emit_off_le he0) (by have := s.typeId.isLt; omega)
    rw [ht64, type_id_key_eq] at hps1
    rw [type_id_key_eq]
    step with hps1 as ⟨o1, out1, hr1⟩
    cases o1 with
    | none =>
      simp only [WP.spec_ok]
      have h1 := emit_seq he0 (emit_of_wrote hr1)
      simpa [List.append_assoc] using emit_stop true
        (Protobuf.scalar 24 s.instanceId.val ++ Protobuf.scalar 32 s.major.val ++
          Protobuf.scalar 40 s.resourceId.val) h1
    | some off1 =>
      have he1 := emit_seq he0 (emit_of_wrote hr1)
      simp only [Bool.and_self] at he1
      step with uuri_instance_id_spec u s h as ⟨i16, hi16⟩
      have hi64 : (core.convert.num.FromU64U16.from i16).val = s.instanceId.val := by
        rw [core.convert.num.FromU64U16.from_val_eq, hi16]
      have hps2 := put_scalar_spec out1 off1 uri.INSTANCE_ID_KEY (core.convert.num.FromU64U16.from i16)
        (emit_off_le he1) (by have := s.instanceId.isLt; omega)
      rw [hi64, instance_id_key_eq] at hps2
      rw [instance_id_key_eq]
      step with hps2 as ⟨o2, out2, hr2⟩
      cases o2 with
      | none =>
        simp only [WP.spec_ok]
        have h2 := emit_seq he1 (emit_of_wrote hr2)
        simpa [List.append_assoc] using emit_stop true
          (Protobuf.scalar 32 s.major.val ++ Protobuf.scalar 40 s.resourceId.val) h2
      | some off2 =>
        have he2 := emit_seq he1 (emit_of_wrote hr2)
        simp only [Bool.and_self] at he2
        step with uuri_major_version_spec u s h as ⟨m8, hm8⟩
        have hm64 : (core.convert.num.FromU64U8.from m8).val = s.major.val := by
          rw [core.convert.num.FromU64U8.from_val_eq, hm8]
        have hps3 := put_scalar_spec out2 off2 uri.MAJOR_VERSION_KEY (core.convert.num.FromU64U8.from m8)
          (emit_off_le he2) (by have := s.major.isLt; omega)
        rw [hm64, major_version_key_eq] at hps3
        rw [major_version_key_eq]
        step with hps3 as ⟨o3, out3, hr3⟩
        cases o3 with
        | none =>
          simp only [WP.spec_ok]
          have h3 := emit_seq he2 (emit_of_wrote hr3)
          simpa [List.append_assoc] using emit_stop true (Protobuf.scalar 40 s.resourceId.val) h3
        | some off3 =>
          have he3 := emit_seq he2 (emit_of_wrote hr3)
          simp only [Bool.and_self] at he3
          step with uuri_resource_id_spec u s h as ⟨r16, hr16⟩
          have hr64 : (core.convert.num.FromU64U16.from r16).val = s.resourceId.val := by
            rw [core.convert.num.FromU64U16.from_val_eq, hr16]
          have hps4 := put_scalar_spec out3 off3 uri.RESOURCE_ID_KEY (core.convert.num.FromU64U16.from r16)
            (emit_off_le he3) (by have := s.resourceId.isLt; omega)
          rw [hr64, resource_id_key_eq] at hps4
          rw [resource_id_key_eq]
          apply WP.spec_mono hps4
          intro r4 hr4
          simpa [List.append_assoc] using emit_seq he3 (emit_of_wrote hr4)
  simp only [core.slice.Slice.is_empty, bind_ok]
  unfold Protobuf.uri
  by_cases hempty : host.length = 0
  · have hauth0 : s.authorityName = "" :=
      (host_empty_iff s).mp (by rw [← hhost_bytes, absBytes_length]; exact hempty)
    simp only [hempty, decide_true, ↓reduceIte, hauth0]
    exact write_scalars out 0#usize [] (emit_empty out 0#usize (by simp))
  · have hauthne : s.authorityName ≠ "" := fun he =>
      hempty (by rw [← absBytes_length, hhost_bytes]; exact (host_empty_iff s).mpr he)
    simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte, hauthne]
    step with put_block_spec out 0#usize uri.AUTHORITY_KEY host as ⟨o0, out0, hr0⟩
    have hlt31 : host.length < 2 ^ 31 := by omega
    have hblock_eq : UInt8.ofNat uri.AUTHORITY_KEY.val :: varint 10 host.length ++ absBytes host =
        block 10 s.authorityName.toUTF8.toList := by
      rw [authority_key_eq, hhost_bytes, block, varint_ten_eq_five _ (by omega)]
      have hlen_eq : host.length = s.authorityName.toUTF8.toList.length := by
        rw [← hhost_bytes, absBytes_length]
      rw [hlen_eq]; rfl
    rw [decide_eq_true hlt31, hblock_eq] at hr0
    cases o0 with
    | none =>
      simp only [WP.spec_ok]
      simpa [List.append_assoc] using emit_stop true
        (Protobuf.scalar 16 s.typeId.val ++ Protobuf.scalar 24 s.instanceId.val ++
          Protobuf.scalar 32 s.major.val ++ Protobuf.scalar 40 s.resourceId.val) hr0
    | some next =>
      exact write_scalars out0 next (block 10 s.authorityName.toUTF8.toList) hr0

theorem encode_uuri_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) (out : Slice U8) :
    uri.encode_uuri u out ⦃ r =>
      match r with
      | (.Ok n, out') =>
          n.val = (Protobuf.uri s).length ∧ (Protobuf.uri s).length ≤ out.length ∧
          out'.length = out.length ∧ Splice out out' 0 (Protobuf.uri s)
      | (.Err e, out') =>
          e = .OutputTooSmall ∧ out' = out ∧ out.length < (Protobuf.uri s).length ⦄ := by
  unfold uri.encode_uuri
  step with encoded_uuri_len_spec u s h as ⟨o, n, ho, hn, _⟩
  subst ho
  by_cases hgt : (Protobuf.uri s).length > out.length
  · have hgt' : n > Slice.len out := by
      change n.val > (Slice.len out).val; rw [hn]; simpa [Slice.len, Slice.length] using hgt
    simp only [hgt', ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial, hgt⟩
  · have hle : (Protobuf.uri s).length ≤ out.length := by omega
    have hgt' : ¬ n > Slice.len out := by
      change ¬ n.val > (Slice.len out).val; rw [hn]; simpa [Slice.len, Slice.length] using hgt
    simp only [hgt', ↓reduceIte]
    step with write_uuri_spec u s h out as ⟨o1, out1, hwr⟩
    obtain ⟨hlen1, hwr1⟩ := hwr
    dsimp only at hlen1 hwr1
    rw [ite_eq_left ⟨rfl, by simpa using hle⟩] at hwr1
    obtain ⟨⟨m, hm, hmv⟩, hsp⟩ := hwr1
    subst hm
    simp only [WP.spec_ok]
    exact ⟨by simpa using hmv, hle, hlen1, hsp⟩

/-! ## `UUri` decoding under GD-1 and `MAX_AUTHORITY_LEN` (`decode_uuri`) -/

/-- GD-1 profile scalar width check for a known numeric `UUri` field (`Protobuf.fields?`). -/
def uriScalarGD (d : Protobuf.Descriptor) (field wt : Nat) (rest : Bytes) : Decoded (Nat × Bytes) := do
  check (wt == 0)
  let (n, after) ← need (readVar 5 rest)
  if n < 2 ^ 32 ∧ n < Protobuf.limit d (field * 8) then .ok (n, after) else .error .outOfRange

/-- One field step of `Protobuf.fields? (some d)` under the GD-1 group bound. -/
def uriFieldStep (d : Protobuf.Descriptor) (f : Protobuf.Fields) (field wt : Nat) (rest : Bytes) :
    Decoded (Protobuf.Fields × Bytes) := do
  if field = 1 then
    let (sbs, after) ← blockStep wt rest
    let host ← need (Protobuf.string? sbs)
    pure ({ f with host := some host }, after)
  else if Protobuf.knownUriNumeric (some d) field then
    let (n, after) ← uriScalarGD d field wt rest
    let next ← match field with
      | 2 => .ok { f with entity := some n }
      | 3 => .ok { f with third := some n }
      | 4 => .ok { f with fourth := some n }
      | 5 => .ok { f with fifth := some n }
      | _ => .error .malformed
    pure (next, after)
  else
    let after ← skipGD field wt rest
    pure (f, after)

/-- `Protobuf.fields? (some d)` under the GD-1 scanner. -/
def fieldsGD (d : Protobuf.Descriptor) : Nat → Protobuf.Fields → Bytes → Decoded Protobuf.Fields
  | _, f, [] => .ok f
  | 0, _, _ :: _ => .error .malformed
  | k + 1, f, x :: xs => do
    let (key, rest) ← need (readVar 5 (x :: xs))
    check (keyValid key)
    let (next, after) ← uriFieldStep d f (key / 8) (key % 8) rest
    fieldsGD d k next after

/-- `Protobuf.uri? d` under the GD-1 scanner. -/
def uriGD (d : Protobuf.Descriptor) (bs : Bytes) : Decoded UUri := do
  let f ← fieldsGD d bs.length {} bs
  need (Protobuf.convert? d f)

theorem fieldsGD_agrees (d : Protobuf.Descriptor) :
    ∀ (k : Nat) (f : Protobuf.Fields) (bs : Bytes),
      Agrees (fieldsGD d k f bs) (Protobuf.fields? (some d) k f bs)
  | _, _, [] => by simp [fieldsGD, Protobuf.fields?, Agrees]
  | 0, _, _ :: _ => by intro _; simp [Protobuf.fields?]
  | k + 1, f, x :: xs => by
    have ih := fieldsGD_agrees d k
    unfold fieldsGD Protobuf.fields?
    simp only [Option.bind_eq_bind]
    refine agrees_bind (agrees_need _) fun ⟨key, rest⟩ => ?_
    refine agrees_bind (agrees_check _) fun _ => ?_
    unfold uriFieldStep
    by_cases h1 : key / 8 = 1
    · simp only [h1, ↓reduceIte, ← blockStep_eq, bind_assoc]
      refine agrees_bind (agrees_check_decide _) fun _ => ?_
      refine agrees_bind (agrees_need _) fun ⟨sbs, after⟩ => ?_
      refine agrees_bind (agrees_need _) fun host => ?_
      exact ih _ _
    · simp only [h1, ↓reduceIte]
      by_cases hkn : Protobuf.knownUriNumeric (some d) (key / 8) = true
      · simp only [hkn, ↓reduceIte]
        unfold uriScalarGD
        simp only [bind_assoc]
        by_cases hwt0 : key % 8 = 0
        · have hkey : key = key / 8 * 8 := by omega
          simp only [hwt0, beq_self_eq_true, check, ↓reduceIte, guard, Option.pure_def,
            Option.bind_some, Bind.bind, Except.bind]
          refine agrees_bind (agrees_need _) fun ⟨n, after⟩ => ?_
          rw [← hkey]
          by_cases hok : n < 2 ^ 32 ∧ n < Protobuf.limit d key
          · simp only [hok, ↓reduceIte, Option.all_some, decide_true, Bool.and_self,
              Option.bind_some, Pure.pure, Except.pure]
            cases key / 8 with
            | zero => exact agrees_none _
            | succ m =>
              cases m with
              | zero => exact agrees_none _
              | succ m =>
                cases m with
                | zero => exact ih _ _
                | succ m =>
                  cases m with
                  | zero => exact ih _ _
                  | succ m =>
                    cases m with
                    | zero => exact ih _ _
                    | succ m =>
                      cases m with
                      | zero => exact ih _ _
                      | succ _ => exact agrees_none _
          · simp only [hok, ↓reduceIte, Option.all_some]
            have hf : (decide (n < 2 ^ 32) && decide (n < Protobuf.limit d key)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            simp only [hf, Bool.false_eq_true, ↓reduceIte, failure, Alternative.failure,
              Option.bind_none]
            exact agrees_none _
        · have hwf : (key % 8 == 0) = false := by simp [hwt0]
          simp only [hwf, Bool.false_eq_true, check, ↓reduceIte, hwt0, guard, failure,
            Alternative.failure, Option.bind_none, Bind.bind, Except.bind]
          exact agrees_none _
      · simp only [hkn, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine agrees_bind (skipGD_agrees _ _ _) fun after => ?_
        exact ih _ _

/-- Every GD-1 `uriGD` outcome agrees with the live `UPProtocol.Wires.Protobuf.uri?`. -/
theorem uriGD_agrees (d : Protobuf.Descriptor) (bs : Bytes) :
    Agrees (uriGD d bs) (Protobuf.uri? d bs) :=
  agrees_bind (fieldsGD_agrees d bs.length {} bs) fun f => agrees_need (Protobuf.convert? d f)

/-- Invariant tying scanned Rust `UriFields` to `Protobuf.Fields`, including per-field limits. -/
structure UriFieldsRel (d : Protobuf.Descriptor) (bs : Slice U8) (r : uri.UriFields)
    (f : Protobuf.Fields) : Prop where
  host : r.host_span.map (fun p => absRange bs p.1.val p.2.val) =
    f.host.map (fun s => s.toUTF8.toList)
  host_bounds : ∀ p, r.host_span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length
  entity : r.entity.map (·.val) = f.entity
  third : r.third.map (·.val) = f.third
  fourth : r.fourth.map (·.val) = f.fourth
  fifth : r.fifth.map (·.val) = f.fifth
  entity_lt : ∀ v, r.entity = some v → v.val < Protobuf.limit d 16
  third_lt : ∀ v, r.third = some v → v.val < Protobuf.limit d 24
  fourth_lt : ∀ v, r.fourth = some v → v.val < Protobuf.limit d 32
  fifth_lt : ∀ v, r.fifth = some v → v.val < Protobuf.limit d 40

/-- Scalar read outcome as a GD-1 decoded `(Nat × Bytes)`. -/
def scalarOut (bs : Slice U8) :
    core.result.Result (U32 × Usize) message.DecodeError → Decoded (Nat × Bytes)
  | .Ok (v, t) => .ok (v.val, (absBytes bs).drop t.val)
  | .Err e => .error (absErr e)

theorem read_uri_scalar_spec (d : uri.UriDescriptor) (field : U32) (wt : U8)
    (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    uri.read_uri_scalar d field wt bs start ⦃ r =>
      scalarOut bs r = uriScalarGD (absDesc d) field.val wt.val ((absBytes bs).drop start.val) ∧
      r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧ r ≠ .Err .GroupDepthExceeded ∧
      ∀ v t, r = .Ok (v, t) →
        start.val < t.val ∧ t.val ≤ bs.length ∧ v.val < Protobuf.limit (absDesc d) (field.val * 8) ⦄ := by
  unfold uri.read_uri_scalar uriScalarGD
  by_cases hw : wt.val = 0
  · have hw' : ¬ (wt != 0#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte, hw, beq_self_eq_true, check]
    rw [get_from bs start hs]
    simp only [bind_ok]
    step with read_uint32_spec (bs.drop start) as ⟨ru, hru, hbu⟩
    rw [absBytes_drop] at hru
    cases hrv : readVar 5 ((absBytes bs).drop start.val) with
    | none =>
      rw [hrv] at hru
      cases ru with
      | Ok _ => simp [uint32Result] at hru
      | Err ve =>
        cases ve <;> simp [uint32Result] at hru
        simp [scalarOut, need, absErr, Bind.bind, Except.bind]
    | some pair =>
      obtain ⟨n, after⟩ := pair
      rw [hrv] at hru
      simp only [Option.map_some] at hru
      by_cases h32 : n < 2 ^ 32
      · rw [ite_eq_left h32] at hru
        cases ru with
        | Err ve => cases ve <;> simp [uint32Result] at hru
        | Ok p =>
          obtain ⟨v, sz⟩ := p
          simp only [uint32Result, Option.some.injEq, Prod.mk.injEq] at hru
          obtain ⟨hvn, hafter⟩ := hru
          obtain ⟨hsz0, hszl⟩ := hbu v sz rfl
          rw [slice_drop_length] at hszl
          simp only [uncurry_apply_pair, lift, bind_ok]
          step with numeric_limit_spec d field as ⟨lim, hlim⟩
          have hv64 : (core.convert.num.FromU64U32.from v).val = v.val :=
            core.convert.num.FromU64U32.from_val_eq v
          by_cases hlt : v.val < Protobuf.limit (absDesc d) (field.val * 8)
          · have hnge : ¬ core.convert.num.FromU64U32.from v ≥ lim := by
              change ¬ (core.convert.num.FromU64U32.from v).val ≥ lim.val; omega
            have hwadd : (core.num.Usize.wrapping_add start sz).val = start.val + sz.val :=
              usize_wadd _ _ (by have := slice_len_le_max bs; omega)
            simp only [hnge, ↓reduceIte, WP.spec_ok]
            refine ⟨?_, by simp, by simp, by simp, fun v' t' hvt => ?_⟩
            · rw [hvn] at hlt
              simp only [scalarOut, need, Bind.bind, Except.bind, hwadd, ← List.drop_drop, hafter,
                hvn, h32, hlt, and_self, ↓reduceIte]
            · simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hvt
              obtain ⟨rfl, rfl⟩ := hvt
              rw [hwadd]; exact ⟨by omega, by omega, hlt⟩
          · have hge : core.convert.num.FromU64U32.from v ≥ lim := by
              change (core.convert.num.FromU64U32.from v).val ≥ lim.val; omega
            simp only [hge, ↓reduceIte, WP.spec_ok]
            have hnf : ¬ (n < 2 ^ 32 ∧ n < Protobuf.limit (absDesc d) (field.val * 8)) := by omega
            refine ⟨?_, by simp, by simp, by simp, fun _ _ h => by cases h⟩
            simp only [scalarOut, need, absErr, Bind.bind, Except.bind, hnf, ↓reduceIte]
      · rw [ite_eq_right h32] at hru
        cases ru with
        | Ok _ => simp [uint32Result] at hru
        | Err ve =>
          cases ve <;> simp [uint32Result] at hru
          have hnf : ¬ (n < 2 ^ 32 ∧ n < Protobuf.limit (absDesc d) (field.val * 8)) := by omega
          simp only [WP.spec_ok]
          refine ⟨?_, by simp, by simp, by simp, fun _ _ h => by cases h⟩
          simp only [scalarOut, need, absErr, Bind.bind, Except.bind, hnf, ↓reduceIte]
  · have hw' : (wt != 0#u8) = true := by simp; scalar_tac
    have hwf : (wt.val == 0) = false := by simp [hw]
    simp [hw', hwf, check, scalarOut, absErr, Bind.bind, Except.bind]

/-- A `read_uri_field` result compared against a GD-1 `uriFieldStep`. -/
def UriStepOut (d : Protobuf.Descriptor) (bs : Slice U8) (start : Nat)
    (r : core.result.Result (uri.UriFields × Usize) message.DecodeError)
    (g : Decoded (Protobuf.Fields × Bytes)) : Prop :=
  r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
  match r, g with
  | .Ok (rf, t), .ok (f, after) =>
      start ≤ t.val ∧ t.val ≤ bs.length ∧ UriFieldsRel d bs rf f ∧
      (absBytes bs).drop t.val = after
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

private theorem read_block_err_malformed (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    message.read_block wt bs start ⦃ r => ∀ e, r = .Err e → e = .Malformed ⦄ := by
  unfold message.read_block
  by_cases hw : wt.val = 2
  · have hw' : ¬ (wt != 2#u8) = true := by simp; scalar_tac
    simp only [hw', Bool.false_eq_true, ↓reduceIte]
    rw [get_from bs start hs]
    simp only [bind_ok]
    step with read_length_delimited_spec as ⟨o, _, _⟩
    cases o with
    | none => simp [WP.spec_ok]
    | some p =>
      obtain ⟨header, length⟩ := p
      simp [lift, bind_ok, WP.spec_ok]
  · have hw' : (wt != 2#u8) = true := by simp; scalar_tac
    simp [hw', WP.spec_ok]

theorem read_uri_field_spec (d : uri.UriDescriptor) (seen : uri.UriFields)
    (field : U32) (wt : U8) (bs : Slice U8) (start : Usize) (f : Protobuf.Fields)
    (hs : start.val ≤ bs.length) (hrel : UriFieldsRel (absDesc d) bs seen f) :
    uri.read_uri_field d seen field wt bs start ⦃ r =>
      UriStepOut (absDesc d) bs start.val r
        (uriFieldStep (absDesc d) f field.val wt.val ((absBytes bs).drop start.val)) ⦄ := by
  unfold uri.read_uri_field uriFieldStep
  by_cases h1 : field.val = 1
  · have h1' : field = 1#u32 := by scalar_tac
    simp only [h1', show (1#u32).val = 1 from rfl, ↓reduceIte]
    obtain ⟨rb, hrb_eq, hrb, hbb⟩ := ok_of_spec (read_block_spec wt bs start hs)
    have hrmal := read_block_err_malformed wt bs start hs
    rw [hrb_eq, WP.spec_ok] at hrmal
    rw [hrb_eq, bind_ok, ← hrb]
    cases rb with
    | Err e =>
      obtain rfl := hrmal e rfl
      simp [blockOut, UriStepOut, absErr, Bind.bind, Except.bind]
    | Ok span =>
      obtain ⟨first, stop⟩ := span
      obtain ⟨hsf, hft, hst⟩ := hbb first stop rfl
      simp only [uncurry_apply_pair]
      step with utf8_range_spec bs first stop hft hst as ⟨b, hb⟩
      cases hs8 : Protobuf.string? (absRange bs first.val stop.val) with
      | none =>
        rw [hs8] at hb
        simp [hb, hs8, blockOut, need, UriStepOut, absErr, Bind.bind, Except.bind]
      | some host =>
        rw [hs8] at hb
        simp only [Option.isSome_some] at hb
        simp only [hb, hs8, ↓reduceIte, WP.spec_ok, blockOut, need, UriStepOut,
          Bind.bind, Except.bind, Except.pure, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and]
        refine ⟨by omega, hst, ?_, trivial⟩
        exact {
          host := by simp only [Option.map_some, Option.some.injEq]; exact (string?_toUTF8 hs8).symm
          host_bounds := fun p hp => by
            simp only [Option.some.injEq] at hp; subst hp; exact ⟨hft, hst⟩
          entity := hrel.entity
          third := hrel.third
          fourth := hrel.fourth
          fifth := hrel.fifth
          entity_lt := hrel.entity_lt
          third_lt := hrel.third_lt
          fourth_lt := hrel.fourth_lt
          fifth_lt := hrel.fifth_lt
        }
  · have h1' : ¬ field = 1#u32 := by scalar_tac
    simp only [h1', h1, ↓reduceIte]
    step with is_known_numeric_field_spec d field as ⟨kn, hkn⟩
    rw [hkn]
    cases hknb : Protobuf.knownUriNumeric (some (absDesc d)) field.val with
    | true =>
      simp only [↓reduceIte]
      step with read_uri_scalar_spec d field wt bs start hs as ⟨rs, hrs, hniu, hnal, hngd, hbs⟩
      rw [← hrs]
      cases rs with
      | Err e =>
        cases e with
        | Malformed => simp [scalarOut, UriStepOut, absErr, Bind.bind, Except.bind]
        | OutOfRange => simp [scalarOut, UriStepOut, absErr, Bind.bind, Except.bind]
        | GroupDepthExceeded => exact absurd rfl hngd
        | InvalidUuid => exact absurd rfl hniu
        | AuthorityTooLong => exact absurd rfl hnal
      | Ok pair =>
        obtain ⟨v, stop⟩ := pair
        obtain ⟨hst0, hstl, hvlim⟩ := hbs v stop rfl
        simp only [uncurry_apply_pair, scalarOut, Bind.bind, Except.bind, Except.pure]
        by_cases h2 : field.val = 2
        · have h2' : field = 2#u32 := by scalar_tac
          simp only [h2', ↓reduceIte, WP.spec_ok, UriStepOut, ne_eq, reduceCtorEq,
            not_false_eq_true, true_and]
          refine ⟨by omega, hstl, ?_, rfl⟩
          exact { hrel with
            entity := by simp
            entity_lt := fun v' hv' => by
              simp only [Option.some.injEq] at hv'; subst hv'; rw [h2] at hvlim; exact hvlim }
        · have h2' : ¬ field = 2#u32 := by scalar_tac
          simp only [h2', ↓reduceIte]
          by_cases h3 : field.val = 3
          · have h3' : field = 3#u32 := by scalar_tac
            simp only [h3', ↓reduceIte, WP.spec_ok, UriStepOut, ne_eq, reduceCtorEq,
              not_false_eq_true, true_and]
            refine ⟨by omega, hstl, ?_, rfl⟩
            exact { hrel with
              third := by simp
              third_lt := fun v' hv' => by
                simp only [Option.some.injEq] at hv'; subst hv'; rw [h3] at hvlim; exact hvlim }
          · have h3' : ¬ field = 3#u32 := by scalar_tac
            simp only [h3', ↓reduceIte]
            by_cases h4 : field.val = 4
            · have h4' : field = 4#u32 := by scalar_tac
              simp only [h4', ↓reduceIte, WP.spec_ok, UriStepOut, ne_eq, reduceCtorEq,
                not_false_eq_true, true_and]
              refine ⟨by omega, hstl, ?_, rfl⟩
              exact { hrel with
                fourth := by simp
                fourth_lt := fun v' hv' => by
                  simp only [Option.some.injEq] at hv'; subst hv'; rw [h4] at hvlim; exact hvlim }
            · have h4' : ¬ field = 4#u32 := by scalar_tac
              simp only [h4', ↓reduceIte]
              by_cases h5 : field.val = 5
              · have h5' : field = 5#u32 := by scalar_tac
                simp only [h5', ↓reduceIte, WP.spec_ok, UriStepOut, ne_eq, reduceCtorEq,
                  not_false_eq_true, true_and]
                refine ⟨by omega, hstl, ?_, rfl⟩
                exact { hrel with
                  fifth := by simp
                  fifth_lt := fun v' hv' => by
                    simp only [Option.some.injEq] at hv'; subst hv'; rw [h5] at hvlim; exact hvlim }
              · exfalso
                cases d <;> simp [Protobuf.knownUriNumeric, absDesc] at hknb <;> omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rsk, hrsk_eq, _, hnor, hniu, hnal, _⟩ := ok_of_spec (skip_unknown_spec field wt bs start hs)
      have hout := skip_unknown_out_spec field wt bs start hs
      rw [hrsk_eq, WP.spec_ok] at hout
      obtain ⟨hrsk, hbsk⟩ := hout
      rw [hrsk_eq, bind_ok, ← hrsk]
      cases rsk with
      | Ok stop =>
        obtain ⟨hs1, hs2⟩ := hbsk stop rfl
        simp only [WP.spec_ok, endOut, UriStepOut, Bind.bind, Except.bind, Except.pure,
          ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        exact ⟨hs1, hs2, hrel, trivial⟩
      | Err e =>
        cases e with
        | Malformed => simp [endOut, UriStepOut, absErr, Bind.bind, Except.bind]
        | OutOfRange => exact absurd rfl hnor
        | GroupDepthExceeded => simp [endOut, UriStepOut, absErr, Bind.bind, Except.bind]
        | InvalidUuid => exact absurd rfl hniu
        | AuthorityTooLong => exact absurd rfl hnal

/-- `read_uri_fields` result compared against `fieldsGD`. -/
def UriFieldsOut (d : Protobuf.Descriptor) (bs : Slice U8)
    (r : core.result.Result uri.UriFields message.DecodeError)
    (g : Decoded Protobuf.Fields) : Prop :=
  r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
  match r, g with
  | .Ok rf, .ok f => UriFieldsRel d bs rf f
  | .Err e, .error e' => absErr e = e'
  | _, _ => False

private theorem read_uri_fields_loop_unfold (d : uri.UriDescriptor) (bs : Slice U8)
    (seen : uri.UriFields) (off : Usize) :
    uri.read_uri_fields_loop d bs seen off =
      (do let r ← uri.read_uri_fields_loop.body d bs seen off
          match r with
          | ControlFlow.cont (s', o') => uri.read_uri_fields_loop d bs s' o'
          | ControlFlow.done x => ok x) := by
  rw [uri.read_uri_fields_loop, loop.eq_1]
  congr 1; funext r; rcases r with ⟨s', o'⟩ | x <;> rfl

private theorem fieldsGD_step (d : Protobuf.Descriptor) (fuel : Nat) (f : Protobuf.Fields)
    (x : UInt8) (xs : Bytes) :
    fieldsGD d (fuel + 1) f (x :: xs) =
      match (readVar 5 (x :: xs)).filter (fun q => keyValid q.1) with
      | none => .error .malformed
      | some (key, rest) =>
        uriFieldStep d f (key / 8) (key % 8) rest >>= fun p => fieldsGD d fuel p.1 p.2 := by
  rw [fieldsGD]
  cases hv : readVar 5 (x :: xs) with
  | none => rfl
  | some p =>
    obtain ⟨key, rest⟩ := p
    by_cases hk : keyValid key = true
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]
    · simp [need, check, hk, Option.filter, Bind.bind, Except.bind]

theorem read_uri_fields_loop_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    ∀ (t : Nat) (seen : uri.UriFields) (off : Usize) (f : Protobuf.Fields) (F : Nat),
      bs.length - off.val = t → off.val ≤ bs.length → bs.length - off.val ≤ F →
      UriFieldsRel (absDesc d) bs seen f →
      uri.read_uri_fields_loop d bs seen off ⦃ r =>
        UriFieldsOut (absDesc d) bs r (fieldsGD (absDesc d) F f ((absBytes bs).drop off.val)) ⦄ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro seen off f F ht hoff hF hrel
  rw [read_uri_fields_loop_unfold]
  unfold uri.read_uri_fields_loop.body
  rw [get_from bs off hoff]
  simp only [bind_ok, core.slice.Slice.is_empty, slice_drop_length]
  set L := absBytes bs with hL
  by_cases he : bs.length - off.val = 0
  · have hnil : L.drop off.val = [] := by
      apply List.drop_eq_nil_of_le; rw [hL, absBytes_length]; omega
    simp only [he, decide_true, ↓reduceIte, hnil, bind_ok, WP.spec_ok, UriFieldsOut, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and]
    cases F <;> exact hrel
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, L.drop off.val = x :: xs := by
      cases h : L.drop off.val with
      | nil =>
        exfalso; have := congrArg List.length h
        simp only [List.length_drop, hL, absBytes_length, List.length_nil] at this; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [hxs, fieldsGD_step]
    step with read_tag_spec (bs.drop off) as ⟨o1, ho1, hb1⟩
    rw [absBytes_drop, ← hL, hxs] at ho1
    rw [← ho1]
    cases o1 with
    | none => simp [UriFieldsOut, absErr]
    | some p =>
      obtain ⟨kt, kl⟩ := p
      obtain ⟨hwt8, _, _, _, hkl0, hkll⟩ := hb1 (kt, kl) rfl
      simp only at hwt8 hkl0 hkll
      rw [slice_drop_length] at hkll
      simp only [Option.map_some]
      have hdiv : (kt.field_num.val * 8 + kt.kind.val) / 8 = kt.field_num.val := by omega
      have hmod : (kt.field_num.val * 8 + kt.kind.val) % 8 = kt.kind.val := by omega
      rw [hdiv, hmod]
      have hwadd : (core.num.Usize.wrapping_add off kl).val = off.val + kl.val :=
        usize_wadd _ _ (by have := slice_len_le_max bs; omega)
      have hrest : List.drop kl.val (x :: xs) = L.drop (off.val + kl.val) := by
        rw [← hxs, List.drop_drop, Nat.add_comm]
      rw [hrest]
      simp only [lift, bind_ok, tag.WireTag.impl.field_number, tag.WireTag.impl.wire_type,
        uncurry_apply_pair]
      set start := core.num.Usize.wrapping_add off kl with hstart
      have hst_val : start.val = off.val + kl.val := hwadd
      have hsl : start.val ≤ bs.length := by omega
      have hdropst : List.drop (off.val + kl.val) L = L.drop start.val := by rw [hst_val]
      rw [hdropst]
      step with read_uri_field_spec d seen kt.field_num kt.kind bs start f hsl hrel as ⟨rf, hrf⟩
      cases hst : uriFieldStep (absDesc d) f kt.field_num.val kt.kind.val (L.drop start.val) with
      | error e' =>
        rw [hst] at hrf
        cases rf with
        | Ok _ => exact absurd hrf.2.2 False.elim
        | Err err =>
          obtain ⟨hniu, hnal, herr⟩ := hrf
          simp only [bind_ok, WP.spec_ok, UriFieldsOut, Bind.bind, Except.bind]
          exact ⟨fun h => hniu (by cases h; rfl), fun h => hnal (by cases h; rfl), herr⟩
      | ok nextPair =>
        obtain ⟨nextF, after⟩ := nextPair
        rw [hst] at hrf
        cases rf with
        | Err _ => exact absurd hrf.2.2 False.elim
        | Ok p1 =>
          obtain ⟨nextSeen, stop⟩ := p1
          obtain ⟨_, _, hst1, hst2, hrel1, hafter⟩ := hrf
          simp only [uncurry_apply_pair, bind_ok, Bind.bind, Except.bind]
          rw [← hstart, hwadd] at hst1
          have hlt : bs.length - stop.val < t := by omega
          have hF' : bs.length - stop.val ≤ F' := by omega
          have hrec := ih (bs.length - stop.val) hlt nextSeen stop nextF F' rfl hst2 hF' hrel1
          rw [← hafter]
          exact hrec

theorem read_uri_fields_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    uri.read_uri_fields d bs ⦃ r =>
      UriFieldsOut (absDesc d) bs r (fieldsGD (absDesc d) bs.length {} (absBytes bs)) ⦄ := by
  unfold uri.read_uri_fields
  have hrel0 : UriFieldsRel (absDesc d) bs
      { host_span := none, entity := none, third := none, fourth := none, fifth := none } {} :=
    ⟨rfl, (fun _ h => by cases h), rfl, rfl, rfl, rfl,
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simpa using read_uri_fields_loop_spec d bs bs.length
    { host_span := none, entity := none, third := none, fourth := none, fifth := none }
    0#usize {} bs.length (by simp) (by simp) (by simp) hrel0

theorem build_authority_spec (bs : Slice U8) (span : Usize × Usize) (host : String)
    (hb : span.1.val ≤ span.2.val ∧ span.2.val ≤ bs.length)
    (hbytes : absRange bs span.1.val span.2.val = host.toUTF8.toList) :
    uri.build_authority bs span ⦃ r =>
      if host.toUTF8.toList.length ≤ 128 then
        ∃ a, r = .Ok a ∧ a.byte_len.val ≤ 128 ∧
          (absArr a.octets).take a.byte_len.val = host.toUTF8.toList
      else r = .Err .AuthorityTooLong ⦄ := by
  rcases span with ⟨first, stop⟩
  unfold uri.build_authority
  dsimp only at hb hbytes ⊢
  step with byte_span_spec bs first stop as ⟨o, ho⟩
  simp only [hb, and_self, ↓reduceIte] at ho
  cases o with
  | none => simp at ho
  | some hslice =>
    simp only [Option.map_some, Option.some.injEq] at ho
    have hsbytes : absBytes hslice = host.toUTF8.toList := by rw [ho, hbytes]
    have hslen : hslice.length = host.toUTF8.toList.length := by
      rw [← absBytes_length, hsbytes]
    have hsllen : (Slice.len hslice).val = hslice.length := by simp [Slice.len, Slice.length]
    by_cases hle : host.toUTF8.toList.length ≤ 128
    · have hngt : ¬ Slice.len hslice > up_core.uri.MAX_AUTHORITY_LEN := by
        change ¬ (Slice.len hslice).val > up_core.uri.MAX_AUTHORITY_LEN.val
        rw [hsllen, hslen, max_authority_len_val]; omega
      simp only [hngt, ↓reduceIte, hle]
      step with authority_from_utf8_bytes_spec hslice as ⟨ra, hra⟩
      rw [hsbytes, string?_eq, fromUTF8?_toUTF8_toList, hslen] at hra
      simp only [hle, ↓reduceIte] at hra
      obtain ⟨a, hok, halen, hab⟩ := hra
      rw [hok]
      simp only [WP.spec_ok]
      exact ⟨a, rfl, by omega, hab⟩
    · have hgt : Slice.len hslice > up_core.uri.MAX_AUTHORITY_LEN := by
        change (Slice.len hslice).val > up_core.uri.MAX_AUTHORITY_LEN.val
        rw [hsllen, hslen, max_authority_len_val]; omega
      simp only [hgt, ↓reduceIte, WP.spec_ok, hle]

theorem convert_uri_fields_spec (d : uri.UriDescriptor) (bs : Slice U8)
    (rf : uri.UriFields) (f : Protobuf.Fields) (hrel : UriFieldsRel (absDesc d) bs rf f) :
    uri.convert_uri_fields d bs rf ⦃ r =>
      match Protobuf.convert? (absDesc d) f with
      | none => r = .Err .Malformed
      | some s =>
        if s.authorityName.toUTF8.toList.length ≤ 128 then
          ∃ u, r = .Ok u ∧ UUriRel u s
        else r = .Err .AuthorityTooLong ⦄ := by
  unfold uri.convert_uri_fields Protobuf.convert?
  cases d with
  | Current =>
    simp only [absDesc]
    have htype : (match rf.entity with | none => ok 0#u16 | some v => uri.low_u16 v)
        ⦃ t => t.val = f.entity.getD 0 ∧ f.entity.getD 0 < 65536 ⦄ := by
      cases he : rf.entity with
      | none =>
        have hfe : f.entity = none := by
          have := hrel.entity; rw [he] at this; cases hf' : f.entity <;> simp_all
        simp [hfe]
      | some v =>
        have hfe : f.entity = some v.val := by have := hrel.entity; rw [he] at this; simpa using this.symm
        have hlt : v.val < 65536 := hrel.entity_lt v he
        step with low_u16_spec v as ⟨t, ht⟩
        rw [hfe, ht]; exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    have hinst : (match rf.third with | none => ok 0#u16 | some v => uri.low_u16 v)
        ⦃ i => i.val = f.third.getD 0 ∧ f.third.getD 0 < 65536 ⦄ := by
      cases he : rf.third with
      | none =>
        have hfe : f.third = none := by
          have := hrel.third; rw [he] at this; cases hf' : f.third <;> simp_all
        simp [hfe]
      | some v =>
        have hfe : f.third = some v.val := by have := hrel.third; rw [he] at this; simpa using this.symm
        have hlt : v.val < 65536 := hrel.third_lt v he
        step with low_u16_spec v as ⟨i, hi⟩
        rw [hfe, hi]; exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    have hmaj : (match rf.fourth with | none => ok 0#u8 | some v => uri.low_u8_of_u32 v)
        ⦃ m => m.val = f.fourth.getD 0 ∧ f.fourth.getD 0 < 256 ⦄ := by
      cases he : rf.fourth with
      | none =>
        have hfe : f.fourth = none := by
          have := hrel.fourth; rw [he] at this; cases hf' : f.fourth <;> simp_all
        simp [hfe]
      | some v =>
        have hfe : f.fourth = some v.val := by have := hrel.fourth; rw [he] at this; simpa using this.symm
        have hlt : v.val < 256 := hrel.fourth_lt v he
        step with low_u8_of_u32_spec v as ⟨m, hm⟩
        rw [hfe, hm]; exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    have hres : (match rf.fifth with | none => ok 0#u16 | some v => uri.low_u16 v)
        ⦃ r16 => r16.val = f.fifth.getD 0 ∧ f.fifth.getD 0 < 65536 ⦄ := by
      cases he : rf.fifth with
      | none =>
        have hfe : f.fifth = none := by
          have := hrel.fifth; rw [he] at this; cases hf' : f.fifth <;> simp_all
        simp [hfe]
      | some v =>
        have hfe : f.fifth = some v.val := by have := hrel.fifth; rw [he] at this; simpa using this.symm
        have hlt : v.val < 65536 := hrel.fifth_lt v he
        step with low_u16_spec v as ⟨r16, hr16⟩
        rw [hfe, hr16]; exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    step with htype as ⟨t16, ht16, htlt⟩
    step with hinst as ⟨i16, hi16, hilt⟩
    step with hmaj as ⟨m8, hm8, hmlt⟩
    step with hres as ⟨r16, hr16, hrlt⟩
    have hff : UUri.fromFields? (f.host.getD "") (f.entity.getD 0) (f.third.getD 0)
        (f.fourth.getD 0) (f.fifth.getD 0) =
        some ⟨f.host.getD "", ⟨_, htlt⟩, ⟨_, hilt⟩, ⟨_, hmlt⟩, ⟨_, hrlt⟩⟩ := by
      simp [UUri.fromFields?, htlt, hilt, hmlt, hrlt]
    rw [hff]
    cases hs : rf.host_span with
    | none =>
      have hfh : f.host = none := by
        have := hrel.host; rw [hs] at this; cases fh' : f.host <;> simp_all
      step with authority_empty_spec as ⟨a, ha0, hab⟩
      step with entity_id_from_parts_spec t16 i16 as ⟨ei, _, heit, heii⟩
      step with uuri_from_packed_fields_spec a ei m8 r16 as ⟨u, hua, hue, hum, hur⟩
      have hlen0 : ("".toUTF8.toList).length ≤ 128 := by rw [empty_toUTF8_toList]; decide
      simp only [hfh, Option.getD_none, hlen0, ↓reduceIte]
      exact ⟨u, rfl, ⟨by rw [hua, ha0]; decide, by rw [hua, hab, empty_toUTF8_toList],
        by rw [hue, heit, ht16], by rw [hue, heii, hi16], by rw [hum, hm8], by rw [hur, hr16]⟩⟩
    | some span =>
      cases hfh : f.host with
      | none =>
        have := hrel.host; rw [hs, hfh] at this; simp at this
      | some host =>
        have hbytes : absRange bs span.1.val span.2.val = host.toUTF8.toList := by
          have := hrel.host; rw [hs, hfh] at this; simpa using this
        step with build_authority_spec bs span host (hrel.host_bounds span hs) hbytes as ⟨ra, hra⟩
        by_cases hle : host.toUTF8.toList.length ≤ 128
        · simp only [hle, ↓reduceIte] at hra
          obtain ⟨a, hok, hal, hab⟩ := hra
          rw [hok]
          step with entity_id_from_parts_spec t16 i16 as ⟨ei, _, heit, heii⟩
          step with uuri_from_packed_fields_spec a ei m8 r16 as ⟨u, hua, hue, hum, hur⟩
          simp only [Option.getD_some, hle, ↓reduceIte]
          exact ⟨u, rfl, ⟨by rw [hua]; exact hal, by rw [hua]; exact hab,
            by rw [hue, heit, ht16], by rw [hue, heii, hi16], by rw [hum, hm8], by rw [hur, hr16]⟩⟩
        · simp only [hle, ↓reduceIte] at hra
          rw [hra]
          simp only [Option.getD_some, hle, ↓reduceIte, WP.spec_ok]
  | PackedAdapter =>
    simp only [absDesc]
    cases hs : rf.host_span with
    | none =>
      have hfh : f.host = none := by
        have := hrel.host; rw [hs] at this; cases fh' : f.host <;> simp_all
      simp [hfh]
    | some span =>
      cases hfh : f.host with
      | none => have := hrel.host; rw [hs, hfh] at this; simp at this
      | some host =>
        have hbytes : absRange bs span.1.val span.2.val = host.toUTF8.toList := by
          have := hrel.host; rw [hs, hfh] at this; simpa using this
        cases he : rf.entity with
        | none =>
          have hfe : f.entity = none := by
            have := hrel.entity; rw [he] at this; cases fe' : f.entity <;> simp_all
          simp [hfe]
        | some packed =>
          have hfe : f.entity = some packed.val := by
            have := hrel.entity; rw [he] at this; simpa using this.symm
          cases ht : rf.third with
          | none =>
            have hft : f.third = none := by
              have := hrel.third; rw [ht] at this; cases ft' : f.third <;> simp_all
            simp [hfe, hft]
          | some maj32 =>
            have hft : f.third = some maj32.val := by
              have := hrel.third; rw [ht] at this; simpa using this.symm
            cases hr : rf.fourth with
            | none =>
              have hfr : f.fourth = none := by
                have := hrel.fourth; rw [hr] at this; cases fr' : f.fourth <;> simp_all
              simp [hfe, hft, hfr]
            | some res32 =>
              have hfr : f.fourth = some res32.val := by
                have := hrel.fourth; rw [hr] at this; simpa using this.symm
              have hplt : packed.val < 2 ^ 32 := hrel.entity_lt packed he
              have hmlt : maj32.val < 256 := hrel.third_lt maj32 ht
              have hrlt : res32.val < 65536 := hrel.fourth_lt res32 hr
              have hff : UUri.fromFields? host (packed.val % 65536) (packed.val / 65536)
                  maj32.val res32.val =
                  some ⟨host, ⟨packed.val % 65536, by omega⟩, ⟨packed.val / 65536, by omega⟩,
                    ⟨maj32.val, hmlt⟩, ⟨res32.val, hrlt⟩⟩ := by
                simp only [UUri.fromFields?, show packed.val % 65536 < 65536 by omega,
                  show packed.val / 65536 < 65536 by omega, hmlt, hrlt, and_self, ↓reduceDIte]
              simp only [hfe, hft, hfr, Option.bind_eq_bind, Option.bind_some, hff]
              step with build_authority_spec bs span host (hrel.host_bounds span hs) hbytes as ⟨ra, hra⟩
              by_cases hle : host.toUTF8.toList.length ≤ 128
              · simp only [hle, ↓reduceIte] at hra
                obtain ⟨a, hok, hal, hab⟩ := hra
                rw [hok]
                step with entity_id_from_packed_spec packed as ⟨ei, hei⟩
                step with low_u8_of_u32_spec maj32 as ⟨m8, hm8⟩
                step with low_u16_spec res32 as ⟨r16, hr16⟩
                step with uuri_from_packed_fields_spec a ei m8 r16 as ⟨u, hua, hue, hum, hur⟩
                simp only [hle, ↓reduceIte]
                exact ⟨u, rfl, ⟨by rw [hua]; exact hal, by rw [hua]; exact hab,
                  by rw [hue, hei], by rw [hue, hei],
                  by rw [hum, hm8]; exact Nat.mod_eq_of_lt hmlt,
                  by rw [hur, hr16]; exact Nat.mod_eq_of_lt hrlt⟩⟩
              · simp only [hle, ↓reduceIte] at hra
                rw [hra]
                simp only [hle, ↓reduceIte, WP.spec_ok]

theorem decode_uuri_spec (d : uri.UriDescriptor) (bs : Slice U8) :
    uri.decode_uuri d bs ⦃ r =>
      (∀ u, r = .Ok u → ∃ s, uriGD (absDesc d) (absBytes bs) = .ok s ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = some s ∧ UUriRel u s) ∧
      (r = .Err .AuthorityTooLong → ∃ s, uriGD (absDesc d) (absBytes bs) = .ok s ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = some s ∧ 128 < s.authorityName.toUTF8.toList.length) ∧
      (r = .Err .Malformed → uriGD (absDesc d) (absBytes bs) = .error .malformed ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .OutOfRange → uriGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → uriGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
      r ≠ .Err .InvalidUuid ⦄ := by
  unfold uri.decode_uuri
  have hag := uriGD_agrees (absDesc d) (absBytes bs)
  step with read_uri_fields_spec d bs as ⟨rf, hrf⟩
  unfold uriGD at hag ⊢
  rw [absBytes_length] at hag ⊢
  cases hgd : fieldsGD (absDesc d) bs.length {} (absBytes bs) with
  | error e' =>
    rw [hgd] at hrf hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases rf with
    | Ok _ => exact absurd hrf.2.2 False.elim
    | Err err =>
      obtain ⟨hniu, hnal, herr⟩ := hrf
      subst herr
      cases err with
      | Malformed =>
        have hnone : Protobuf.uri? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | OutOfRange =>
        have hnone : Protobuf.uri? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [absErr, hnone]
      | GroupDepthExceeded => simp [absErr]
      | InvalidUuid => exact absurd rfl hniu
      | AuthorityTooLong => exact absurd rfl hnal
  | ok f =>
    rw [hgd] at hrf hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases rf with
    | Err _ => exact absurd hrf.2.2 False.elim
    | Ok fields =>
      obtain ⟨_, _, hrel⟩ := hrf
      step with convert_uri_fields_spec d bs fields f hrel as ⟨ru, hru⟩
      cases hconv : Protobuf.convert? (absDesc d) f with
      | none =>
        rw [hconv] at hru hag
        have hnone : Protobuf.uri? (absDesc d) (absBytes bs) = none := hag (by decide)
        simp [hru, need, hnone]
      | some s =>
        rw [hconv] at hru hag
        have hsome : Protobuf.uri? (absDesc d) (absBytes bs) = some s := hag
        by_cases hle : s.authorityName.toUTF8.toList.length ≤ 128
        · simp only [hle, ↓reduceIte] at hru
          obtain ⟨u, rfl, hurel⟩ := hru
          refine ⟨fun u' hu' => ?_, by simp, by simp, by simp, by simp, by simp⟩
          cases core.result.Result.Ok.inj hu'
          exact ⟨s, by simp [need], hsome, hurel⟩
        · simp only [hle, ↓reduceIte] at hru
          rw [hru]
          refine ⟨by simp, fun _ => ⟨s, by simp [need], hsome, by omega⟩, by simp, by simp, by simp, by simp⟩

/-! ## `ProtobufUUriCodec` (`codec.rs`) -/

theorem protobuf_uuri_codec_clone_spec (c : codec.ProtobufUUriCodec) :
    codec.ProtobufUUriCodec.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  simp [codec.ProtobufUUriCodec.Insts.CoreCloneClone.clone]

theorem protobuf_uuri_codec_new_spec (d : uri.UriDescriptor) :
    codec.ProtobufUUriCodec.impl.new d ⦃ c => c.descriptor = d ⦄ := by
  simp [codec.ProtobufUUriCodec.impl.new]

theorem protobuf_uuri_codec_current_spec :
    codec.ProtobufUUriCodec.impl.CURRENT ⦃ c => absDesc c.descriptor = .current ⦄ := by
  unfold codec.ProtobufUUriCodec.impl.CURRENT codec.ProtobufUUriCodec.impl.new
  simp [absDesc]

theorem protobuf_uuri_codec_packed_adapter_spec :
    codec.ProtobufUUriCodec.impl.PACKED_ADAPTER ⦃ c => absDesc c.descriptor = .packedAdapter ⦄ := by
  unfold codec.ProtobufUUriCodec.impl.PACKED_ADAPTER codec.ProtobufUUriCodec.impl.new
  simp [absDesc]

theorem protobuf_uuri_codec_descriptor_spec (c : codec.ProtobufUUriCodec) :
    codec.ProtobufUUriCodec.impl.descriptor c ⦃ d => d = c.descriptor ⦄ := by
  simp [codec.ProtobufUUriCodec.impl.descriptor]

theorem protobuf_uuri_codec_eq_spec (a b : codec.ProtobufUUriCodec) :
    codec.ProtobufUUriCodec.Insts.CoreCmpPartialEqProtobufUUriCodec.eq a b ⦃ r =>
      r = decide (absDesc a.descriptor = absDesc b.descriptor) ⦄ := by
  unfold codec.ProtobufUUriCodec.Insts.CoreCmpPartialEqProtobufUUriCodec.eq
  exact uri_descriptor_eq_spec a.descriptor b.descriptor

theorem protobuf_uuri_codec_wire_format_spec (c : codec.ProtobufUUriCodec) :
    codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.wire_format c ⦃ id =>
      id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId ⦄ := by
  simp [codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.wire_format,
    protobuf_wire_format_id_spec]

theorem protobuf_uuri_codec_encode_spec (c : codec.ProtobufUUriCodec)
    (msg : up_core.uri.UUri) (s : UUri) (h : UUriRel msg s) (out : Slice U8) :
    codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.encode c msg out ⦃ r =>
      match absDesc c.descriptor with
      | .current =>
        match r with
        | (.Ok n, out') =>
            n.val = (Protobuf.uri s).length ∧ (Protobuf.uri s).length ≤ out.length ∧
            out'.length = out.length ∧ Splice out out' 0 (Protobuf.uri s)
        | (.Err e, out') =>
            absCode e = 8 ∧ out' = out ∧ out.length < (Protobuf.uri s).length
      | .packedAdapter =>
        ∃ e, r = (.Err e, out) ∧ absCode e = 12 ⦄ := by
  unfold codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.encode
  cases hd : c.descriptor with
  | Current =>
    simp only [absDesc]
    obtain ⟨⟨r0, out1⟩, henc, hr⟩ := ok_of_spec (encode_uuri_spec msg s h out)
    rw [henc]
    simp only [bind_ok, uncurry_apply_pair]
    cases r0 with
    | Ok n =>
      simp only [WP.spec_ok]
      exact hr
    | Err e =>
      obtain ⟨rfl, rfl, hlt⟩ := hr
      step with encodeerror_to_status_code_spec .OutputTooSmall as ⟨uc, huc⟩
      exact ⟨huc, hlt⟩
  | PackedAdapter =>
    simp only [absDesc]
    step with ustatuscode_unimplemented_spec as ⟨uc, _, huc⟩
    exact ⟨uc, rfl, huc⟩

theorem protobuf_uuri_codec_decode_into_spec (c : codec.ProtobufUUriCodec)
    (bytes : Slice U8) (out : up_core.uri.UUri) :
    codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.decode_into c bytes out ⦃ r =>
      match r with
      | (.Ok _, decoded) =>
          ∃ s, uriGD (absDesc c.descriptor) (absBytes bytes) = .ok s ∧
            Protobuf.uri? (absDesc c.descriptor) (absBytes bytes) = some s ∧
            UUriRel decoded s
      | (.Err e, out') =>
          out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (∀ s, uriGD (absDesc c.descriptor) (absBytes bytes) = .ok s →
            128 < s.authorityName.toUTF8.toList.length) ⦄ := by
  unfold codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.decode_into
  step with decode_uuri_spec c.descriptor bytes as ⟨r0, hok, hatl, hmal, hoor, hdep, hniu⟩
  cases r0 with
  | Ok decoded =>
    simp only [WP.spec_ok]
    exact hok decoded rfl
  | Err err =>
    simp only
    step with decodeerror_to_status_code_spec err as ⟨uc, huc⟩
    cases err with
    | Malformed =>
      refine ⟨Or.inl huc, fun s hs => ?_⟩
      rw [(hmal rfl).1] at hs; cases hs
    | OutOfRange =>
      refine ⟨Or.inr (Or.inr huc), fun s hs => ?_⟩
      rw [(hoor rfl).1] at hs; cases hs
    | GroupDepthExceeded =>
      refine ⟨Or.inr (Or.inl huc), fun s hs => ?_⟩
      rw [hdep rfl] at hs; cases hs
    | InvalidUuid => exact absurd rfl hniu
    | AuthorityTooLong =>
      refine ⟨Or.inl huc, fun s hs => ?_⟩
      obtain ⟨s', hs', _, hgt⟩ := hatl rfl
      rw [hs'] at hs
      cases Except.ok.inj hs
      exact hgt

end UpWireProtobufCore
