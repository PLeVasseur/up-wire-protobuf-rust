-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.MessageCodec

/-!
# Headline Refinement Theorems — `UpWireProtobufCore.Headline`

Every extracted function in `UpWireProtobufCore.Funs` (and `FunsExternal`) returns successfully
in Aeneas and meets its stated postcondition anchored directly against the live pinned
`up-spec-lean4` `v0.12.1` (`UPProtocol.Spec.Basics.{UUID,UStatus,UUri,UAttributes}` and
`UPProtocol.Spec.Wires.Protobuf`). `UpWireProtobufCore.Witness` instantiates every headline
theorem on concrete extracted arguments.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires
open UPProtocol.Wires.Protobuf (readVar readU64 readBlock keyValid maxField varint little takeWord
  int32Bytes attributesRepresentable)
open UpWireProtobufCore.Messages (Agrees anyValidGD statusGD writeStatusGD Decoded need)

namespace UpWireProtobufCore.Headline

/-! ## `skip.rs` -/

/-- `skip::GroupStackLimit::clone` -/
theorem groupstacklimit_clone_refines (x : skip.GroupStackLimit) :
    ∃ r, skip.GroupStackLimit.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (L rest : Bytes), scanResult L (.Err r) ≠ some (.remainder rest)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (groupstacklimit_clone_spec x)
  exact ⟨r, h, hr, fun L rest => scanResult_err L r rest⟩

/-- `skip::store_field` -/
theorem store_field_refines {N : Usize} (buf : Array U32 N) (i : Usize) (b : U32) :
    ∃ r, skip.store_field buf i b = ok r ∧ (r.val = buf.val.set i.val b ∧
      (i.val < N.val → ∀ fuel (xs : Bytes),
        Protobuf.skipGroups fuel ((r.val.take (i.val + 1)).reverse.map (·.val)) xs =
          Protobuf.skipGroups fuel (b.val :: (buf.val.take i.val).reverse.map (·.val)) xs)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (store_field_spec buf i b)
  refine ⟨r, h, hr, fun hi fuel xs => ?_⟩
  rw [hr, push_set buf.val (·.val) i.val b (by simpa using hi)]

/-- `skip::skip_fixed` -/
theorem skip_fixed_refines (wt : U8) (body : Slice U8) (h0 : wt.val ≠ 0) (h2 : wt.val ≠ 2) :
    ∃ o, skip.skip_fixed wt body = ok o ∧ ((∀ field, wt.val ≠ 3 →
        o.map (fun n => (absBytes body).drop n.val) =
          Protobuf.skipFieldValue field wt.val (absBytes body)) ∧
      (wt.val = 3 → o = none) ∧ ∀ n ∈ o, n.val ≤ body.length) := by
  obtain ⟨o, h, hv, hb⟩ := ok_of_spec (skip_fixed_spec wt body h0 h2)
  exact ⟨o, h, (valueRest_anchor hv).1, (valueRest_anchor hv).2, hb⟩

/-- `skip::skip_value` -/
theorem skip_value_refines (wt : U8) (body : Slice U8) :
    ∃ o, skip.skip_value wt body = ok o ∧ ((∀ field, wt.val ≠ 3 →
        o.map (fun n => (absBytes body).drop n.val) =
          Protobuf.skipFieldValue field wt.val (absBytes body)) ∧
      (wt.val = 3 → o = none) ∧ ∀ n ∈ o, n.val ≤ body.length) := by
  obtain ⟨o, h, hv, hb⟩ := ok_of_spec (skip_value_spec wt body)
  exact ⟨o, h, (valueRest_anchor hv).1, (valueRest_anchor hv).2, hb⟩

/-- `skip::skip_field`: `GD-1` `skipFieldValue`, which is the pinned `Protobuf.skipFieldValue` on
every run that stays within 64 open groups and the distinct depth error otherwise. -/
theorem skip_field_refines (field : U32) (wt : U8) (bs : Slice U8) :
    ∃ r, skip.skip_field field wt bs = ok r ∧
      (scanResult (absBytes bs) r = GD1.skipFieldValue field.val wt.val (absBytes bs) ∧
      (if wt.val = 3 ∧ GD1.fits bs.length [field.val] (absBytes bs) = false
       then r = .Err .GroupDepthExceeded
       else scanResult (absBytes bs) r =
         (Protobuf.skipFieldValue field.val wt.val (absBytes bs)).map GD1.Scan.remainder) ∧
      ∀ p, r = .Ok p → p.val ≤ bs.length) := by
  obtain ⟨r, h, hs, hb⟩ := ok_of_spec (skip_field_spec field wt bs)
  obtain ⟨r', h', hf⟩ := field_frozen field wt bs
  have hr : r' = r := by rw [h] at h'; simpa using h'.symm
  subst hr
  exact ⟨r', h, hs, hf, hb⟩

/-- `skip::skip_group`: `GD-1` `skipGroups len [field]`, which is the pinned `Protobuf.skipGroups`
on every run that stays within 64 open groups and the distinct depth error otherwise. -/
theorem skip_group_refines (field : U32) (bs : Slice U8) :
    ∃ r, skip.skip_group field bs = ok r ∧ (scanResult (absBytes bs) r =
        GD1.skipGroups bs.length [field.val] (absBytes bs) ∧
      (if GD1.fits bs.length [field.val] (absBytes bs)
       then scanResult (absBytes bs) r =
         (Protobuf.skipGroups bs.length [field.val] (absBytes bs)).map GD1.Scan.remainder
       else r = .Err .GroupDepthExceeded) ∧
      ∀ p, r = .Ok p → 0 < p.val ∧ p.val ≤ bs.length) := by
  obtain ⟨r, h, hs, hb⟩ := ok_of_spec (skip_group_spec field bs)
  refine ⟨r, h, hs, ?_, hb⟩
  rw [GD1.skipGroups_eq] at hs
  split
  · rename_i hf; rwa [ite_eq_left hf] at hs
  · rename_i hf
    rw [ite_eq_right hf] at hs
    cases r with
    | Ok n => simp [scanResult] at hs
    | Err e => cases e <;> simp_all [scanResult]

/-! ## `tag.rs` -/

/-- `tag::low_three_bits`: extracts the 3-bit wire type code of a raw protobuf field key. -/
theorem low_three_bits_refines (v : U64) :
    ∃ r, tag.low_three_bits v = ok r ∧ (r.val = v.val % 8 ∧
      (keyValid v.val = true → v.val = (v.val / 8) * 8 + r.val)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (low_three_bits_spec v)
  exact ⟨r, h, hr, fun _ => by omega⟩

/-- `tag::u32_to_u64`: lossless widening for field numbers up to `Protobuf.maxField`. -/
theorem u32_to_u64_refines (v : U32) :
    ∃ r, tag.u32_to_u64 v = ok r ∧ (r.val = v.val ∧
      (1 ≤ v.val → v.val ≤ maxField → ∀ wt < 8, keyValid (r.val * 8 + wt) = true)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (u32_to_u64_spec v)
  exact ⟨r, h, hr, fun h1 h2 wt hwt => (keyValid_of_parts r.val wt (by omega) (by omega) hwt).1⟩

/-- `tag::u8_to_u64`: lossless widening for wire type codes in `Protobuf.keyValid`. -/
theorem u8_to_u64_refines (v : U8) :
    ∃ r, tag.u8_to_u64 v = ok r ∧ (r.val = v.val ∧
      (v.val < 8 → ∀ f, 1 ≤ f → f ≤ maxField → keyValid (f * 8 + r.val) = true)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (u8_to_u64_spec v)
  exact ⟨r, h, hr, fun hlt f h1 h2 => (keyValid_of_parts f r.val h1 h2 (by omega)).1⟩

/-- `tag::WireTag::clone` -/
theorem wiretag_clone_refines (x : tag.WireTag) :
    ∃ r, tag.WireTag.Insts.CoreCloneClone.clone x = ok r ∧
      (r = x ∧ keyValid r.raw.val = keyValid x.raw.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wiretag_clone_spec x)
  exact ⟨r, h, hr, by rw [hr]⟩

/-- `tag::WireTag::new` -/
theorem new_refines (field : U32) (wt : U8) :
    ∃ o, tag.WireTag.impl.new field wt = ok o ∧ (o.map (fun k => (k.field_num.val, k.kind.val, k.raw.val)) =
        if 1 ≤ field.val ∧ field.val ≤ maxField ∧ wt.val < 8
        then some (field.val, wt.val, field.val * 8 + wt.val) else none) :=
  ok_of_spec (new_spec field wt)

/-- `tag::WireTag::from_raw_key` -/
theorem from_raw_key_refines (key : U64) :
    ∃ o, tag.WireTag.impl.from_raw_key key = ok o ∧ (o.map (fun k => (k.field_num.val, k.kind.val, k.raw.val)) =
        if keyValid key.val then some (key.val / 8, key.val % 8, key.val) else none) :=
  ok_of_spec (from_raw_key_spec key)

/-- `tag::WireTag::field_number` -/
theorem field_number_refines (k : tag.WireTag) :
    ∃ r, tag.WireTag.impl.field_number k = ok r ∧ (r = k.field_num ∧
      (k.raw.val = k.field_num.val * 8 + k.kind.val → k.kind.val < 8 →
        r.val = k.raw.val / 8 ∧ (keyValid k.raw.val = true ↔ 1 ≤ r.val ∧ r.val ≤ maxField))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (field_number_spec k)
  refine ⟨r, h, hr, fun hraw hk => ?_⟩
  subst hr
  have hd : k.raw.val / 8 = k.field_num.val := by omega
  refine ⟨hd.symm, ?_⟩
  simp only [keyValid, hd, decide_eq_true_eq]

/-- `tag::WireTag::wire_type` -/
theorem wire_type_refines (k : tag.WireTag) :
    ∃ r, tag.WireTag.impl.wire_type k = ok r ∧ (r = k.kind ∧
      (k.raw.val = k.field_num.val * 8 + k.kind.val → k.kind.val < 8 → r.val = k.raw.val % 8) ∧
      ∀ f (xs : Bytes), 6 ≤ r.val → Protobuf.skipFieldValue f r.val xs = none) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wire_type_spec k)
  refine ⟨r, h, hr, fun hraw hk => by subst hr; omega, fun f xs h6 => skipFieldValue_reserved f _ xs h6⟩

/-- `tag::WireTag::raw_key` -/
theorem raw_key_refines (k : tag.WireTag) :
    ∃ r, tag.WireTag.impl.raw_key k = ok r ∧ (r = k.raw ∧
      (k.raw.val = k.field_num.val * 8 + k.kind.val → k.kind.val < 8 → 1 ≤ k.field_num.val →
        k.field_num.val ≤ maxField → keyValid r.val = true)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (raw_key_spec k)
  refine ⟨r, h, hr, fun hraw hk h1 h2 => ?_⟩
  subst hr; rw [hraw]
  exact (keyValid_of_parts _ _ h1 h2 hk).1

/-- `tag::WireType::clone` -/
theorem wiretype_clone_refines (x : tag.WireType) :
    ∃ r, tag.WireType.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ f (xs : Bytes), Protobuf.skipFieldValue f (wireCode r) xs =
        Protobuf.skipFieldValue f (wireCode x) xs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wiretype_clone_spec x)
  exact ⟨r, h, hr, fun f xs => by rw [hr]⟩

/-- `tag::WireType::from_raw` -/
theorem from_raw_refines (code : U8) :
    ∃ r, tag.WireType.impl.from_raw code = ok r ∧
      (r.map wireCode = (if code.val < 6 then some code.val else none) ∧
      (r = none → ∀ f (xs : Bytes), Protobuf.skipFieldValue f code.val xs = none)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (from_raw_spec code)
  refine ⟨r, h, hr, fun hn f xs => skipFieldValue_reserved f _ xs ?_⟩
  rw [hn] at hr
  by_contra hlt
  simp [show code.val < 6 by omega] at hr

/-- `tag::WireType::as_raw` -/
theorem as_raw_refines (kind : tag.WireType) :
    ∃ r, tag.WireType.impl.as_raw kind = ok r ∧ (r.val = wireCode kind ∧
      ∀ f, 1 ≤ f → f ≤ maxField → keyValid (f * 8 + r.val) = true ∧ (f * 8 + r.val) % 8 = r.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (as_raw_spec kind)
  refine ⟨r, h, hr, fun f h1 h2 => ?_⟩
  have := keyValid_of_parts f r.val h1 h2 (by have := wireCode_lt kind; omega)
  exact ⟨this.1, this.2.2⟩

/-- `tag::MAX_FIELD` -/
theorem max_field_refines : ∃ m, tag.MAX_FIELD = ok m ∧ m.val = maxField :=
  ok_of_spec max_field_spec

/-- `tag::is_valid_field_key` -/
theorem is_valid_field_key_refines (key : U64) :
    ∃ b, tag.is_valid_field_key key = ok b ∧ (b = keyValid key.val) :=
  ok_of_spec (is_valid_field_key_spec key)

/-- `tag::read_tag` -/
theorem read_tag_refines (bs : Slice U8) :
    ∃ o, tag.read_tag bs = ok o ∧ (o.map (fun p => (p.1.field_num.val * 8 + p.1.kind.val, (absBytes bs).drop p.2.val)) =
        (readVar 5 (absBytes bs)).filter (fun q => keyValid q.1) ∧
      ∀ p ∈ o, p.1.kind.val < 8 ∧ 1 ≤ p.1.field_num.val ∧ p.1.field_num.val ≤ maxField ∧
        p.1.raw.val = p.1.field_num.val * 8 + p.1.kind.val ∧
        0 < p.2.val ∧ p.2.val ≤ bs.length) :=
  ok_of_spec (read_tag_spec bs)

/-! ## `varint.rs` -/

/-- `varint::VarintError::clone` -/
theorem varinterror_clone_refines (x : varint.VarintError) :
    ∃ r, varint.VarintError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ L : Bytes, uint32Result L (.Err r) = uint32Result L (.Err x)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (varinterror_clone_spec x)
  exact ⟨r, h, hr, fun L => by rw [hr]⟩

/-- `varint::low_u8`: extracts the low byte used when emitting `Protobuf.varint`. -/
theorem low_u8_refines (v : U64) :
    ∃ r, varint.low_u8 v = ok r ∧ (r.val = v.val % 256 ∧
      (v.val < 128 → varint 10 v.val = [UInt8.ofNat r.val])) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (low_u8_spec v)
  refine ⟨r, h, hr, fun hlt => ?_⟩
  rw [varint_succ]
  have hge : ¬ 128 ≤ v.val := by omega
  simp [hge, hr, Nat.mod_eq_of_lt (by omega : v.val < 256)]

/-- `varint::low_u32`: lossless low 32-bit narrowing for `Protobuf.readVar 5` uint32 values. -/
theorem low_u32_refines (v : U64) :
    ∃ r, varint.low_u32 v = ok r ∧ (r.val = v.val % 2 ^ 32 ∧
      (v.val < 2 ^ 32 → varint 10 r.val = varint 10 v.val)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (low_u32_spec v)
  exact ⟨r, h, hr, fun hlt => by rw [hr, Nat.mod_eq_of_lt hlt]⟩

/-- `varint::read_bounded_varint` -/
theorem read_bounded_varint_refines (bs : Slice U8) (k : Usize) (hk : k.val ≤ 10) :
    ∃ r, varint.read_bounded_varint bs k = ok r ∧ VarAgree (absBytes bs) r (readVar k.val (absBytes bs)) :=
  ok_of_spec (read_bounded_varint_spec bs k hk)

/-- `varint::read_varint` -/
theorem read_varint_refines (bs : Slice U8) :
    ∃ o, varint.read_varint bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readU64 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length) :=
  ok_of_spec (read_varint_spec bs)

/-- `varint::read_canonical_varint`: rejects non-minimal/overlong varint encodings. -/
theorem read_canonical_varint_refines (bs : Slice U8) :
    ∃ o, varint.read_canonical_varint bs = ok o ∧
      (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
        (readU64 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length) ∧
      ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧
        p.2.val = (varint 10 p.1.val).length) :=
  ok_of_spec (read_canonical_varint_spec bs)

/-- `varint::read_varint_at_most_five_bytes` -/
theorem read_varint_at_most_five_bytes_refines (bs : Slice U8) :
    ∃ o, varint.read_varint_at_most_five_bytes bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readVar 5 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧ p.1.val < 2 ^ 35) :=
  ok_of_spec (read_varint_at_most_five_bytes_spec bs)

/-- `varint::store_byte` -/
theorem store_byte_refines {N : Usize} (buf : Array U8 N) (i : Usize) (b : U8) :
    ∃ r, varint.store_byte buf i b = ok r ∧ (r.val = buf.val.set i.val b ∧
      ∀ pre : Bytes, (buf.val.take i.val).map (fun x => UInt8.ofNat x.val) = pre →
        i.val < N.val → (r.val.take (i.val + 1)).map (fun x => UInt8.ofNat x.val) = pre ++ [UInt8.ofNat b.val]) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (store_byte_spec buf i b)
  refine ⟨r, h, hr, fun pre hpre hi => ?_⟩
  rw [hr, append_set buf i b hi, hpre]

/-- `varint::write_varint` -/
theorem write_varint_refines (v : U64) :
    ∃ r, varint.write_varint v = ok r ∧ ((r.1.val.take r.2.val).map (fun x => UInt8.ofNat x.val) =
      varint 10 v.val ∧ (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      1 ≤ r.2.val ∧ r.2.val ≤ 10 ∧ r.2.val = (varint 10 v.val).length) :=
  ok_of_spec (write_varint_spec v)

/-- `varint::read_uint32` -/
theorem read_uint32_refines (bs : Slice U8) :
    ∃ r, varint.read_uint32 bs = ok r ∧ (uint32Result (absBytes bs) r = (readVar 5 (absBytes bs)).map
        (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) → 0 < n.val ∧ n.val ≤ bs.length) :=
  ok_of_spec (read_uint32_spec bs)

/-- `varint::read_canonical_uint32`: rejects overlong uint32 varints as `Malformed` and
values ≥ `2^32` as `OutOfRange`. -/
theorem read_canonical_uint32_refines (bs : Slice U8) :
    ∃ r, varint.read_canonical_uint32 bs = ok r ∧
      (uint32Result (absBytes bs) r =
        ((readVar 5 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length)).map
          (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) →
        0 < n.val ∧ n.val ≤ bs.length ∧ n.val = (varint 10 v.val).length) :=
  ok_of_spec (read_canonical_uint32_spec bs)

/-- `varint::read_length_delimited` -/
theorem read_length_delimited_refines (bs : Slice U8) :
    ∃ o, varint.read_length_delimited bs = ok o ∧ (o.map (fun p => (((absBytes bs).drop p.1.val).take p.2.val,
        ((absBytes bs).drop p.1.val).drop p.2.val)) = readBlock (absBytes bs) ∧
      ∀ p ∈ o, 0 < p.1.val ∧ p.1.val + p.2.val ≤ bs.length) :=
  ok_of_spec (read_length_delimited_spec bs)

/-! ## `up-core` items -/

/-- `up_core::status::UCode::to_i32` -/
theorem ucode_to_i32_refines (c : up_core.status.UCode) :
    ∃ r, up_core.status.UCode.impl.to_i32 c = ok r ∧
      (r.val = ucodeNum c ∧ (({ code := Int32.ofInt r.val } : UStatus).code).toInt = ucodeNum c) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (ucode_to_i32_spec c)
  refine ⟨r, h, hr, ?_⟩
  have := Int32.toInt_ofInt_of_le (n := r.val) (by scalar_tac) (by scalar_tac)
  simpa [hr] using this

/-- `up_core::status::UStatusCode::from_code` -/
theorem ustatuscode_from_code_refines (c : up_core.status.UCode) :
    ∃ r, up_core.status.UStatusCode.impl.from_code c = ok r ∧
      (r.raw.val = ucodeNum c ∧ (({ code := absCode r } : UStatus).code).toInt = ucodeNum c) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (ustatuscode_from_code_spec c)
  refine ⟨r, h, hr, ?_⟩
  have := Int32.toInt_ofInt_of_le (n := r.raw.val) (by scalar_tac) (by scalar_tac)
  simpa [absCode, hr] using this

/-- `up_core::status::UStatusCode::OK` -/
theorem ustatuscode_ok_refines :
    ∃ c, up_core.status.UStatusCode.impl.OK = ok c ∧
      (({ code := absCode c } : UStatus).code = 0 ∧ c.raw = 0#i32) := by
  obtain ⟨c, h, h1, h2⟩ := ok_of_spec ustatuscode_ok_spec
  exact ⟨c, h, h2, h1⟩

/-- `up_core::status::UStatusCode::INVALID_ARGUMENT` -/
theorem ustatuscode_invalid_argument_refines :
    ∃ c, up_core.status.UStatusCode.impl.INVALID_ARGUMENT = ok c ∧
      (({ code := absCode c } : UStatus).code = 3 ∧ c.raw = 3#i32) := by
  obtain ⟨c, h, h1, h2⟩ := ok_of_spec ustatuscode_invalid_argument_spec
  exact ⟨c, h, h2, h1⟩

/-- `up_core::status::UStatusCode::RESOURCE_EXHAUSTED` -/
theorem ustatuscode_resource_exhausted_refines :
    ∃ c, up_core.status.UStatusCode.impl.RESOURCE_EXHAUSTED = ok c ∧
      (({ code := absCode c } : UStatus).code = 8 ∧ c.raw = 8#i32) := by
  obtain ⟨c, h, h1, h2⟩ := ok_of_spec ustatuscode_resource_exhausted_spec
  exact ⟨c, h, h2, h1⟩

/-- `up_core::status::UStatusCode::OUT_OF_RANGE` -/
theorem ustatuscode_out_of_range_refines :
    ∃ c, up_core.status.UStatusCode.impl.OUT_OF_RANGE = ok c ∧
      (({ code := absCode c } : UStatus).code = 11 ∧ c.raw = 11#i32) := by
  obtain ⟨c, h, h1, h2⟩ := ok_of_spec ustatuscode_out_of_range_spec
  exact ⟨c, h, h2, h1⟩

/-- `up_core::status::UStatusCode::UNIMPLEMENTED` -/
theorem ustatuscode_unimplemented_refines :
    ∃ c, up_core.status.UStatusCode.impl.UNIMPLEMENTED = ok c ∧
      (({ code := absCode c } : UStatus).code = 12 ∧ c.raw = 12#i32) := by
  obtain ⟨c, h, h1, h2⟩ := ok_of_spec ustatuscode_unimplemented_spec
  exact ⟨c, h, h2, h1⟩

/-- `up_core::status::UStatusCode::from_raw` -/
theorem ustatuscode_from_raw_refines (raw : I32) :
    ∃ c, up_core.status.UStatusCode.impl.from_raw raw = ok c ∧
      ((({ code := absCode c } : UStatus).code = Int32.ofInt raw.val) ∧ c.raw = raw) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (ustatuscode_from_raw_spec raw)
  exact ⟨c, h, by simp [absCode, hc], hc⟩

/-- `up_core::status::UStatusCode::raw_code` -/
theorem ustatuscode_raw_code_refines (c : up_core.status.UStatusCode) :
    ∃ r, up_core.status.UStatusCode.impl.raw_code c = ok r ∧
      (r = c.raw ∧ (({ code := absCode c } : UStatus).code).toInt = r.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (ustatuscode_raw_code_spec c)
  exact ⟨r, h, hr, by subst hr; simp [absCode]⟩

/-- `up_core::status::UStatusCode::eq` -/
theorem ustatuscode_eq_refines (a b : up_core.status.UStatusCode) :
    ∃ r, up_core.status.UStatusCode.Insts.CoreCmpPartialEqUStatusCode.eq a b = ok r ∧
      (r = decide (({ code := absCode a } : UStatus).code = ({ code := absCode b } : UStatus).code)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (ustatuscode_eq_spec a b)
  refine ⟨r, h, ?_⟩
  rw [hr]
  simp only [decide_eq_decide]
  constructor
  · intro heq; simp [absCode, heq]
  · intro heq
    have hi := congrArg Int32.toInt heq
    have ha : (absCode a).toInt = a.raw.val := by
      unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
    have hb : (absCode b).toInt = b.raw.val := by
      unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
    rw [ha, hb] at hi
    exact IScalar.eq_of_val_eq hi

/-- `up_core::status::UStatus::with_details` -/
theorem ustatus_with_details_refines (c : up_core.status.UStatusCode) (m : Option Str)
    (d : Slice (Slice U8)) (t : Option String)
    (ht : m.map absBytes = t.map (fun s => s.toUTF8.toList)) :
    ∃ s, up_core.status.UStatus.impl.with_details c m d = ok s ∧
      (specStatus s.status_code t s.detail_payloads.val =
        { code := absCode c, message := t, details := d.val.map absBytes } ∧
      s.developer_message.map absBytes = t.map (fun x => x.toUTF8.toList)) := by
  obtain ⟨s, h, hc, hm, hd⟩ := ok_of_spec (ustatus_with_details_spec c m d)
  exact ⟨s, h, by simp [specStatus, hc, hd], by rw [hm, ht]⟩

/-- `up_core::status::UStatus::code` -/
theorem ustatus_code_refines (s : up_core.status.UStatus) :
    ∃ c, up_core.status.UStatus.impl.code s = ok c ∧
      absCode c = (specStatus s.status_code none s.detail_payloads.val).code := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (ustatus_code_spec s)
  exact ⟨c, h, by simp [specStatus, hc]⟩

/-- `up_core::status::UStatus::message` -/
theorem ustatus_message_refines (s : up_core.status.UStatus) (t : Option String)
    (ht : s.developer_message.map absBytes = t.map (fun x => x.toUTF8.toList)) :
    ∃ m, up_core.status.UStatus.impl.message s = ok m ∧
      m.map absBytes = (specStatus s.status_code t s.detail_payloads.val).message.map (fun x => x.toUTF8.toList) := by
  obtain ⟨m, h, hm⟩ := ok_of_spec (ustatus_message_spec s)
  exact ⟨m, h, by simp [specStatus, hm, ht]⟩

/-- `up_core::status::UStatus::details` -/
theorem ustatus_details_refines (s : up_core.status.UStatus) :
    ∃ d, up_core.status.UStatus.impl.details s = ok d ∧
      d.val.map absBytes = (specStatus s.status_code none s.detail_payloads.val).details := by
  obtain ⟨d, h, hd⟩ := ok_of_spec (ustatus_details_spec s)
  exact ⟨d, h, by simp [specStatus, hd]⟩

/-- `up_core::uuid::UUID::from_words` -/
theorem from_words_refines (m l : U64) :
    ∃ u, up_core.uuid.UUID.impl.from_words m l = ok u ∧
      ((absUuid u).msb.val = m.val ∧ (absUuid u).lsb.val = l.val) :=
  ok_of_spec (from_words_spec m l)

/-- `up_core::uuid::UUID::msb` -/
theorem msb_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.msb u = ok r ∧ (r = msbWord u ∧ r.val = (absUuid u).msb.val) :=
  ok_of_spec (msb_spec u)

/-- `up_core::uuid::UUID::lsb` -/
theorem lsb_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.lsb u = ok r ∧ (r = lsbWord u ∧ r.val = (absUuid u).lsb.val) :=
  ok_of_spec (lsb_spec u)

/-- `up_core::uuid::UUID::version` -/
theorem uuid_version_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.version u = ok r ∧ r.val = (absUuid u).version :=
  ok_of_spec (uuid_version_spec u)

/-- `up_core::uuid::UUID::variant` -/
theorem uuid_variant_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.variant u = ok r ∧ r.val = (absUuid u).variant :=
  ok_of_spec (uuid_variant_spec u)

/-- `up_core::uuid::UUID::is_uprotocol` -/
theorem uuid_is_uprotocol_refines (u : up_core.uuid.UUID) :
    ∃ b, up_core.uuid.UUID.impl.is_uprotocol u = ok b ∧ b = (absUuid u).isV7 :=
  ok_of_spec (uuid_is_uprotocol_spec u)

/-! ## `message.rs` -/

/-- `message::DecodeError::clone` -/
theorem decodeerror_clone_refines (x : message.DecodeError) :
    ∃ r, message.DecodeError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ L : Bytes, offScan L (.Err r) = offScan L (.Err x)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodeerror_clone_spec x)
  exact ⟨r, h, hr, fun L => by rw [hr]⟩

/-- `message::DecodeError::from(GroupStackLimit)` -/
theorem decodeerror_from_group_stack_limit_refines (e : skip.GroupStackLimit) :
    ∃ r, message.DecodeError.Insts.CoreConvertFromGroupStackLimit.from e = ok r ∧
      (∀ L : Bytes, offScan L (.Err r) = scanResult L (.Err e)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodeerror_from_group_stack_limit_spec e)
  refine ⟨r, h, fun L => ?_⟩
  subst hr; cases e <;> rfl

/-- `message::DecodeError::from(VarintError)` -/
theorem decodeerror_from_varint_error_refines (e : varint.VarintError) :
    ∃ r, message.DecodeError.Insts.CoreConvertFromVarintError.from e = ok r ∧
      (absCode { raw := match r with | .Malformed => 3#i32 | .OutOfRange => 11#i32 | .GroupDepthExceeded => 8#i32 | .InvalidUuid => 3#i32 | .AuthorityTooLong => 3#i32 } =
        decodeErrorStatusRaw r ∧
      match e with
      | .Malformed => r = .Malformed ∧ (({ code := decodeErrorStatusRaw r } : UStatus).code = 3)
      | .OutOfRange => r = .OutOfRange ∧ (({ code := decodeErrorStatusRaw r } : UStatus).code = 11)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodeerror_from_varint_error_spec e)
  refine ⟨r, h, ?_, ?_⟩
  · subst hr; cases e <;> rfl
  · subst hr; cases e <;> exact ⟨rfl, rfl⟩

/-- `message::DecodeError::to_status_code` -/
theorem decodeerror_to_status_code_refines (e : message.DecodeError) :
    ∃ c, message.DecodeError.impl.to_status_code e = ok c ∧
      (({ code := absCode c } : UStatus).code = decodeErrorStatusRaw e) :=
  ok_of_spec (decodeerror_to_status_code_spec e)

/-- `message::EncodeError::clone` -/
theorem encodeerror_clone_refines (x : message.EncodeError) :
    ∃ r, message.EncodeError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (s : UStatus) (out : Slice U8), AtomicOut s out (.Err r, out) ↔ AtomicOut s out (.Err x, out)) := by
  have h : message.EncodeError.Insts.CoreCloneClone.clone x = ok x := by
    simp [message.EncodeError.Insts.CoreCloneClone.clone]
  exact ⟨x, h, rfl, fun _ _ => Iff.rfl⟩

/-- `message::EncodeError::to_status_code` -/
theorem encodeerror_to_status_code_refines (e : message.EncodeError) :
    ∃ c, message.EncodeError.impl.to_status_code e = ok c ∧
      (({ code := absCode c } : UStatus).code = encodeErrorStatusRaw e) :=
  ok_of_spec (encodeerror_to_status_code_spec e)

/-- `message::skip_error` -/
theorem skip_error_refines (e : skip.GroupStackLimit) :
    ∃ r, message.skip_error e = ok r ∧ ((r = .Malformed ∨ r = .GroupDepthExceeded) ∧
      ∀ (L p : Bytes), offScan L (.Err r) = scanResult L (.Err e) ∧
        scanResult L (.Err e) ≠ some (.remainder p)) :=
  ok_of_spec (skip_error_spec e)

/-- `message::skip_unknown` -/
theorem skip_unknown_refines (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    ∃ r, message.skip_unknown field wt bs start = ok r ∧
      (offScan (absBytes bs) r = GD1.skipFieldValue field.val wt.val ((absBytes bs).drop start.val) ∧
      (if wt.val = 3 ∧ GD1.fits ((absBytes bs).drop start.val).length [field.val]
          ((absBytes bs).drop start.val) = false
       then r = .Err .GroupDepthExceeded
       else offScan (absBytes bs) r =
         (Protobuf.skipFieldValue field.val wt.val ((absBytes bs).drop start.val)).map GD1.Scan.remainder) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
      ∀ p, r = .Ok p → start.val ≤ p.val ∧ p.val ≤ bs.length) := by
  obtain ⟨r, h, hs1, hne, hniu, hnal, hb⟩ := ok_of_spec (skip_unknown_spec field wt bs start hs)
  refine ⟨r, h, hs1, ?_, hne, hniu, hnal, hb⟩
  rw [GD1.skipFieldValue_eq] at hs1
  split
  · rename_i hd
    rw [ite_eq_left hd] at hs1
    cases r with
    | Ok p => simp [offScan] at hs1
    | Err e => cases e <;> simp_all [offScan, errScan]
  · rename_i hd
    rwa [ite_eq_right hd] at hs1

/-- `message::read_block` -/
theorem read_block_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, message.read_block wt bs start = ok r ∧
      (blockOut bs r = (if wt.val = 2 then Messages.need (readBlock ((absBytes bs).drop start.val))
          else .error .malformed) ∧
      ∀ f t, r = .Ok (f, t) → start.val < f.val ∧ f.val ≤ t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_block_spec wt bs start hs)
  exact ⟨r, h, by rw [h1]; rfl, h2⟩

/-- `message::byte_span` -/
theorem byte_span_refines (bs : Slice U8) (f t : Usize) :
    ∃ o, message.byte_span bs f t = ok o ∧
      (o.map absBytes = (if f.val ≤ t.val ∧ t.val ≤ bs.length then some (absRange bs f.val t.val) else none) ∧
      ∀ L : Bytes, L = absBytes bs → ∀ x ∈ o, absBytes x = (L.drop f.val).take (t.val - f.val)) := by
  obtain ⟨o, h, ho⟩ := ok_of_spec (byte_span_spec bs f t)
  refine ⟨o, h, ho, fun L hL x hx => ?_⟩
  subst hL; rw [hx] at ho
  split at ho
  · simp only [Option.map_some, Option.some.injEq] at ho; rw [ho]; rfl
  · simp at ho

private theorem continuation_byte_invalid_utf8 (b : U8)
    (h : (toUInt8 b).isUTF8ContinuationByte = true) :
    Protobuf.string? [toUInt8 b] = none := by
  have hb : b &&& 192#u8 = 128#u8 := by
    have h1 := beq_iff_eq.mp h
    apply UScalar.eq_of_val_eq
    have h2 := congrArg UInt8.toNat h1
    simpa [UInt8.toNat_and, UScalar.val_and] using h2
  have h1 : ¬ b &&& 128#u8 = 0#u8 := by
    intro heq
    have h192 : (b &&& 128#u8) &&& 192#u8 = 0#u8 := by rw [heq]; rfl
    have hcomm : (b &&& 128#u8) &&& 192#u8 = (b &&& 192#u8) &&& 128#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and]
      have : ∀ x : Nat, (x &&& 128) &&& 192 = (x &&& 192) &&& 128 := by
        intro x; rw [Nat.and_assoc, Nat.and_assoc]; congr 1
      exact this b.val
    rw [hcomm, hb] at h192
    cases h192
  have h2 : ¬ b &&& 224#u8 = 192#u8 := by
    intro heq
    have h192 : (b &&& 224#u8) &&& 192#u8 = 192#u8 := by rw [heq]; rfl
    have hcomm : (b &&& 224#u8) &&& 192#u8 = b &&& 192#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and, Nat.and_assoc]; rfl
    rw [hcomm, hb] at h192
    cases h192
  have h3 : ¬ b &&& 240#u8 = 224#u8 := by
    intro heq
    have h192 : (b &&& 240#u8) &&& 192#u8 = 192#u8 := by rw [heq]; rfl
    have hcomm : (b &&& 240#u8) &&& 192#u8 = b &&& 192#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and, Nat.and_assoc]; rfl
    rw [hcomm, hb] at h192
    cases h192
  have h4 : ¬ b &&& 248#u8 = 240#u8 := by
    intro heq
    have h192 : (b &&& 248#u8) &&& 192#u8 = 192#u8 := by rw [heq]; rfl
    have hcomm : (b &&& 248#u8) &&& 192#u8 = b &&& 192#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and, Nat.and_assoc]; rfl
    rw [hcomm, hb] at h192
    cases h192
  let bs : Slice U8 := Slice.from [b] (by scalar_tac)
  have h0 : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have hspec := utf8_range_spec bs 0#usize 1#usize (by simp) (by simp [bs])
  have hrun : message.is_valid_utf8_range bs 0#usize 1#usize = ok false := by
    unfold message.is_valid_utf8_range
    have hgt1 : ¬ (0#usize > 1#usize) := by decide
    have hgt2 : ¬ (1#usize > Slice.len bs) := by
      have : Slice.len bs = 1#usize := by apply UScalar.eq_of_val_eq; simp [bs, Slice.len]
      rw [this]; decide
    simp only [hgt1, hgt2, ↓reduceIte]
    rw [is_valid_utf8_range_loop_unfold]
    unfold message.is_valid_utf8_range_loop.body
    have hlt01 : 0#usize < 1#usize := by decide
    simp only [hlt01, ↓reduceIte, core.slice.Slice.get, core.slice.index.Usize.get,
      Slice.getElem?_Usize_eq, bs, Slice.from_val, h0, List.getElem?_cons_zero,
      lift, bind_ok, h1, h2, h3, h4]
  rw [hrun, WP.spec_ok] at hspec
  have hrange : absRange bs 0 1 = [toUInt8 b] := by
    simp [absRange, absBytes, bs, toUInt8]
  rw [h0, h1v, hrange] at hspec
  cases hstr : Protobuf.string? [toUInt8 b] with
  | none => rfl
  | some s => rw [hstr] at hspec; simp at hspec

/-- `message::is_utf8_continuation`: `10xxxxxx`; a lone continuation byte is not a `Protobuf.string?`. -/
theorem is_utf8_continuation_refines (b : U8) :
    ∃ r, message.is_utf8_continuation b = ok r ∧ (r = (toUInt8 b).isUTF8ContinuationByte ∧
      (r = true → Protobuf.string? [toUInt8 b] = none)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (is_utf8_continuation_spec b)
  exact ⟨r, h, hr, fun ht => continuation_byte_invalid_utf8 b (by rw [← hr]; exact ht)⟩

/-- `message::is_valid_utf8_range` -/
theorem is_valid_utf8_range_refines (bs : Slice U8) (f t : Usize) :
    ∃ r, message.is_valid_utf8_range bs f t = ok r ∧
      (r = (decide (f.val ≤ t.val ∧ t.val ≤ bs.length) && (Protobuf.string? (absRange bs f.val t.val)).isSome)) := by
  by_cases hb : f.val ≤ t.val ∧ t.val ≤ bs.length
  · obtain ⟨r, h, hr⟩ := ok_of_spec (utf8_range_spec bs f t hb.1 hb.2)
    exact ⟨r, h, by simp [hb, hr]⟩
  · obtain ⟨r, h, hr⟩ := ok_of_spec (is_valid_utf8_range_spec bs f t)
    refine ⟨r, h, ?_⟩
    have hrf : r = false := by
      cases r with
      | false => rfl
      | true => exact absurd ⟨(hr.mp rfl).1, (hr.mp rfl).2.1⟩ hb
    simp [hrf, hb]

/-- `message::put_byte` -/
theorem put_byte_refines (out : Slice U8) (offset : Usize) (b : U8) :
    ∃ r, message.put_byte out offset b = ok r ∧
      (Wrote out offset.val [UInt8.ofNat b.val] r ∧
      ∀ c : Bytes, c = [UInt8.ofNat b.val] → Wrote out offset.val c r) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_byte_spec out offset b)
  exact ⟨r, h, hr, fun c hc => hc ▸ hr⟩

/-- `message::put_bytes` -/
theorem put_bytes_refines (out : Slice U8) (offset : Usize) (src : Slice U8) (hoff : offset.val ≤ out.length) :
    ∃ r, message.put_bytes out offset src = ok r ∧
      (Wrote out offset.val (absBytes src) r ∧
      ∀ c : Bytes, c = absBytes src → Wrote out offset.val c r) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_bytes_spec out offset src hoff)
  exact ⟨r, h, hr, fun c hc => hc ▸ hr⟩

/-- `message::put_varint` -/
theorem put_varint_refines (out : Slice U8) (offset : Usize) (v : U64) (hoff : offset.val ≤ out.length) :
    ∃ r, message.put_varint out offset v = ok r ∧ Wrote out offset.val (varint 10 v.val) r :=
  ok_of_spec (put_varint_spec out offset v hoff)

/-- `message::representable_len_u64` -/
theorem representable_len_u64_refines (len : Usize) :
    ∃ o, message.representable_len_u64 len = ok o ∧
      (o.map (·.val) = if len.val < 2 ^ 31 then some len.val else none) ∧
      (∀ n ∈ o, varint 10 n.val = varint 5 len.val) := by
  obtain ⟨o, h, ho⟩ := ok_of_spec (representable_len_u64_spec len)
  refine ⟨o, h, ho, fun n hn => ?_⟩
  simp only [Option.mem_def] at hn; subst hn
  split at ho
  · rename_i hlt
    simp only [Option.map_some, Option.some.injEq] at ho
    rw [ho]; exact varint_ten_eq_five len.val (by omega)
  · simp at ho

/-- `message::put_block` -/
theorem put_block_refines (out : Slice U8) (offset : Usize) (key : U8) (src : Slice U8) :
    ∃ r, message.put_block out offset key src = ok r ∧
      (Emit (decide (src.length < 2 ^ 31)) out offset.val
        (UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src) r ∧
      (src.length < 2 ^ 31 → UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src =
        Protobuf.block (UInt8.ofNat key.val) (absBytes src))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_block_spec out offset key src)
  refine ⟨r, h, hr, fun hl => ?_⟩
  have := block_eq key.val (absBytes src) (by rw [absBytes_length]; exact hl)
  rw [absBytes_length] at this; exact this

/-- `message::block_len` -/
theorem block_len_refines (src : Slice U8) :
    ∃ r, message.block_len src = ok r ∧
      (match r with
       | none => 2 ^ 31 ≤ src.length
       | some n => src.length < 2 ^ 31 ∧ ∀ key : UInt8, n.val = (Protobuf.block key (absBytes src)).length) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (block_len_spec src)
  refine ⟨r, h, ?_⟩
  cases r with
  | none => exact hr
  | some n =>
    obtain ⟨h31, hn⟩ := hr
    refine ⟨h31, fun key => ?_⟩
    rw [varint_ten_eq_five _ (by omega)] at hn
    simp only [Protobuf.block, List.length_append, List.length_cons, absBytes_length, hn]; omega

/-- `message::bytes_eq` -/
theorem bytes_eq_refines (left right : Slice U8) :
    ∃ b, message.bytes_eq left right = ok b ∧
      (b = decide ((absBytes left : Bytes) = (absBytes right : Bytes))) :=
  ok_of_spec (bytes_eq_spec left right)

/-! ## `uuid.rs` -/

/-- `uuid::MSB_KEY` -/
theorem msb_key_refines :
    ∃ k, uuid.MSB_KEY = k ∧ ∀ id : UUID, id.msb.val ≠ 0 → (Protobuf.uuid id).head? = some (toByte k) :=
  ⟨_, rfl, fun id h => by simp [msb_key_eq, Protobuf.uuid, Protobuf.word, h]⟩

/-- `uuid::LSB_KEY` -/
theorem lsb_key_refines :
    ∃ k, uuid.LSB_KEY = k ∧ ∀ id : UUID, id.msb.val = 0 → id.lsb.val ≠ 0 →
      (Protobuf.uuid id).head? = some (toByte k) :=
  ⟨_, rfl, fun id h0 h => by simp [lsb_key_eq, Protobuf.uuid, Protobuf.word, h0, h]⟩

/-- `uuid::fixed64_field` -/
theorem fixed64_field_refines (key : U8) (word : U64) :
    ∃ a, uuid.fixed64_field key word = ok a ∧ (a.val.map toByte = toByte key :: little 8 word.val ∧
      (word.val ≠ 0 → ∀ (w : Fin (2 ^ 64)), w.val = word.val → a.val.map toByte = Protobuf.word (toByte key) w)) := by
  obtain ⟨a, h, ha⟩ := ok_of_spec (fixed64_field_spec key word)
  refine ⟨a, h, ha, fun hw w hv => ?_⟩
  rw [word_nonzero _ _ (by omega), ha, hv]

/-- `uuid::uuid_message` -/
theorem uuid_message_refines (id : up_core.uuid.UUID) :
    ∃ r, uuid.uuid_message id = ok r ∧
      ((r.1.val.take r.2.val).map toByte = Protobuf.uuid (absUuid id) ∧
      (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      (r.2.val = 0 ∨ r.2.val = 9 ∨ r.2.val = 18) ∧ r.2.val ≤ 18 ∧
      r.2.val = (Protobuf.uuid (absUuid id)).length) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := ok_of_spec (uuid_message_spec id)
  exact ⟨r, h, h1, h2, h3, by omega, h4⟩

/-- `uuid::MAX_UUID_LEN` -/
theorem max_uuid_len_refines :
    ∃ m, uuid.MAX_UUID_LEN = m ∧ (∀ id : UUID, (Protobuf.uuid id).length ≤ m.val) ∧
      ∃ id : UUID, (Protobuf.uuid id).length = m.val := by
  have hm : uuid.MAX_UUID_LEN.val = 18 := by unfold uuid.MAX_UUID_LEN; rfl
  refine ⟨_, rfl, fun id => ?_, ⟨1, 1⟩, by rw [hm]; decide⟩
  have hw : ∀ (k : UInt8) (w : Fin (2 ^ 64)), (Protobuf.word k w).length ≤ 9 := by
    intro k w
    by_cases h : w.val = 0
    · rw [word_zero k w h]; simp
    · rw [word_nonzero k w h]; simp [little_length]
  have h1 := hw 9 id.msb; have h2 := hw 17 id.lsb
  rw [hm]
  simp only [Protobuf.uuid, List.length_append]
  omega

/-- `uuid::encode_uuid` -/
theorem encode_uuid_refines (id : up_core.uuid.UUID) (out : Slice U8) :
    ∃ r, uuid.encode_uuid id out = ok r ∧
      (match r with
       | (.Ok n, out') => n.val = (Protobuf.uuid (absUuid id)).length ∧
           (Protobuf.uuid (absUuid id)).length ≤ out.length ∧ out'.length = out.length ∧
           Splice out out' 0 (Protobuf.uuid (absUuid id))
       | (.Err e, out') => e = .OutputTooSmall ∧ out' = out ∧
           out.length < (Protobuf.uuid (absUuid id)).length) := by
  obtain ⟨⟨r, out'⟩, h, hr⟩ := ok_of_spec (encode_uuid_spec id out)
  refine ⟨_, h, ?_⟩
  cases r <;> exact hr

/-- `uuid::read_word` -/
theorem read_word_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ o, uuid.read_word wt bs start = ok o ∧
      (o.map (fun w => (w.val, (absBytes bs).drop (start.val + 8))) =
        (if wt.val = 1 then takeWord 8 ((absBytes bs).drop start.val) else none) ∧
      ∀ w ∈ o, start.val + 8 ≤ bs.length) :=
  ok_of_spec (read_word_spec wt bs start hs)

/-- `uuid::decode_uuid` -/
theorem decode_uuid_refines (bs : Slice U8) :
    ∃ r, uuid.decode_uuid bs = ok r ∧
      (uuidRes r = GD1.uuid? (absBytes bs) ∧ r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧
      r ≠ .Err .AuthorityTooLong ∧
      (∀ u, r = .Ok u → Protobuf.uuid? (absBytes bs) = some (absUuid u)) ∧
      (r = .Err .Malformed → Protobuf.uuid? (absBytes bs) = none)) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := ok_of_spec (decode_uuid_spec bs)
  exact ⟨r, h, h1, h2, h3, h4, (uuidRes_frozen _ r h1).1, (uuidRes_frozen _ r h1).2⟩

/-- `uuid::decode_uprotocol_uuid`: enforces RFC 9562 UUIDv7 (`UUID.isV7`) fail-closed. -/
theorem decode_uprotocol_uuid_refines (bs : Slice U8) :
    ∃ r, uuid.decode_uprotocol_uuid bs = ok r ∧
      ((∀ u, r = .Ok u → Protobuf.uuid? (absBytes bs) = some (absUuid u) ∧ (absUuid u).isV7 = true) ∧
      (r = .Err .InvalidUuid → ∃ u, Protobuf.uuid? (absBytes bs) = some u ∧ u.isV7 = false) ∧
      (r = .Err .Malformed → Protobuf.uuid? (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → GD1.uuid? (absBytes bs) = some none) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .AuthorityTooLong) :=
  ok_of_spec (decode_uprotocol_uuid_spec bs)

/-! ## `status.rs` -/

/-- `status::StatusFields::clone` -/
theorem statusfields_clone_refines (x : status.StatusFields) :
    ∃ r, status.StatusFields.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (bs : Slice U8) (s : UStatus), StatusRel bs r s ↔ StatusRel bs x s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (statusfields_clone_spec x)
  exact ⟨r, h, hr, fun bs s => by rw [hr]⟩

/-- `status::DecodedStatus::clone` -/
theorem decodedstatus_clone_refines (x : status.DecodedStatus) :
    ∃ r, status.DecodedStatus.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ s : UStatus, ViewRel r s ↔ ViewRel x s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodedstatus_clone_spec x)
  exact ⟨r, h, hr, fun s => by rw [hr]⟩

/-- `status::DecodedStatus::code` -/
theorem decodedstatus_code_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ c, status.DecodedStatus.impl.code v = ok c ∧ absCode c = s.code :=
  ok_of_spec (view_code_spec v s h)

/-- `status::DecodedStatus::message_bytes` -/
theorem decodedstatus_message_bytes_refines (v : status.DecodedStatus) (s : UStatus)
    (h : ViewRel v s) :
    ∃ o, status.DecodedStatus.impl.message_bytes v = ok o ∧
      (o.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
      ∀ m ∈ o, Protobuf.string? (absBytes m) = s.message) := by
  obtain ⟨o, h1, ho⟩ := ok_of_spec (view_message_bytes_spec v s h)
  refine ⟨o, h1, ho, fun m hm => ?_⟩
  simp only [Option.mem_def] at hm
  subst hm
  cases ht : s.message with
  | none => rw [ht] at ho; simp at ho
  | some t =>
    rw [ht] at ho
    simp only [Option.map_some, Option.some.injEq] at ho
    rw [ho, string?_eq]; exact fromUTF8?_toUTF8_toList t

/-- `status::DecodedStatus::message`: real extracted `from_utf8` decode over validated message bytes. -/
theorem decodedstatus_message_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ o, status.DecodedStatus.impl.message v = ok o ∧
      o.map absBytes = s.message.map (fun t => t.toUTF8.toList) :=
  ok_of_spec (view_message_spec v s h)

/-- `status::DecodedStatus::detail_count` -/
theorem decodedstatus_detail_count_refines (v : status.DecodedStatus) (s : UStatus)
    (h : ViewRel v s) :
    ∃ n, status.DecodedStatus.impl.detail_count v = ok n ∧ n.val = s.details.length :=
  ok_of_spec (view_detail_count_spec v s h)

/-- `status::DecodedStatus::details` -/
theorem decodedstatus_details_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ d, status.DecodedStatus.impl.details v = ok d ∧ (d.input = v.input ∧
      CursorRel d.input s 0 d.offset.val ∧ d.remaining.val = s.details.length) :=
  ok_of_spec (view_details_spec v s h)

/-- `status::StatusDetails::clone` -/
theorem statusdetails_clone_refines (d : status.StatusDetails) :
    ∃ r, status.StatusDetails.Insts.CoreCloneClone.clone d = ok r ∧ (r = d ∧
      ∀ (s : UStatus) (k : Nat), CursorRel r.input s k r.offset.val ↔ CursorRel d.input s k d.offset.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (statusdetails_clone_spec d)
  exact ⟨r, h, hr, fun _ _ => by rw [hr]⟩

/-- `status::StatusDetails::remaining` -/
theorem statusdetails_remaining_refines (d : status.StatusDetails) (s : UStatus) (k : Nat)
    (hn : k + d.remaining.val = s.details.length) :
    ∃ n, status.StatusDetails.impl.remaining d = ok n ∧
      (n = d.remaining ∧ k + n.val = s.details.length) := by
  obtain ⟨n, h, heq⟩ := ok_of_spec (statusdetails_remaining_spec d)
  exact ⟨n, h, heq, by rw [heq]; exact hn⟩

/-- `status::StatusDetails::size_hint_bounds` -/
theorem statusdetails_size_hint_bounds_refines (d : status.StatusDetails) (s : UStatus) (k : Nat)
    (hn : k + d.remaining.val = s.details.length) :
    ∃ p, status.StatusDetails.impl.size_hint_bounds d = ok p ∧
      (p = (d.remaining, some d.remaining) ∧ k + p.1.val = s.details.length) := by
  obtain ⟨p, h, heq⟩ := ok_of_spec (statusdetails_size_hint_bounds_spec d)
  exact ⟨p, h, heq, by rw [heq]; exact hn⟩

/-- `status::StatusDetails::next_item`: real extracted detail iterator step. -/
theorem statusdetails_next_item_refines (d : status.StatusDetails) (s : UStatus) (k : Nat)
    (hc : CursorRel d.input s k d.offset.val) (hn : k + d.remaining.val = s.details.length) :
    ∃ r, status.StatusDetails.impl.next_item d = ok r ∧
      (match r.1 with
       | none => k = s.details.length ∧ r.2 = d
       | some item => s.details[k]? = some (absBytes item) ∧
           r.2.input = d.input ∧ CursorRel r.2.input s (k + 1) r.2.offset.val ∧
           r.2.remaining.val = d.remaining.val - 1) :=
  ok_of_spec (statusdetails_next_item_spec d s k hc hn)

/-- Draining `DecodedStatus::details` through extracted `StatusDetails::next_item` yields
all `UStatus.details` in message order. -/
theorem details_all_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ ds, (do let d ← status.DecodedStatus.impl.details v
              drainDetails d.remaining.val d) = ok ds ∧ ds.map absBytes = s.details :=
  ok_of_spec (details_all v s h)

/-- `status::fill_slots`: populates caller-supplied slots from a decoded status's details. -/
theorem fill_slots_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s)
    (slots : Slice (Slice U8)) (count : Usize) (hcnt : count.val = s.details.length)
    (hfit : count.val ≤ slots.length) :
    ∃ r, status.fill_slots
        (Shared0T.Insts.CoreMarkerCopy (Slice U8))
        SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8
        v.input slots count = ok r ∧
      (r.1 = true ∧ r.2.length = slots.length ∧
       (r.2.val.take count.val).map absBytes = s.details) := by
  unfold status.fill_slots
  exact ok_of_spec (fill_slots_loop_spec v.input s count hcnt count.val slots 0#usize 0#usize
    (by simp) (by simp) hfit (by simpa using cursor_start h) (by simp))

/-- `status::DecodedStatus::to_status`: real extracted `to_status` constructing `up_core::UStatus`. -/
theorem decodedstatus_to_status_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s)
    (slots : Slice (Slice U8)) :
    ∃ r, status.DecodedStatus.impl.to_status v slots = ok r ∧
      (if s.details.length ≤ slots.length then
        ∃ u, r.1 = some u ∧ absCode u.status_code = s.code ∧
          u.developer_message.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
          u.detail_payloads.val.map absBytes = s.details ∧
          r.2.length = slots.length
       else r.1 = none ∧ r.2 = slots) :=
  ok_of_spec (view_to_status_spec v s h slots)

/-- `status::opt_bytes_eq` -/
theorem opt_bytes_eq_refines (a b : Option (Slice U8)) :
    ∃ r, status.opt_bytes_eq a b = ok r ∧
      r = decide ((a.map absBytes : Option Bytes) = (b.map absBytes : Option Bytes)) :=
  ok_of_spec (opt_bytes_eq_spec a b)

/-- `status::details_iter_eq` -/
theorem details_iter_eq_refines (v1 v2 : status.DecodedStatus) (s1 s2 : UStatus)
    (h1 : ViewRel v1 s1) (h2 : ViewRel v2 s2) (count : Usize)
    (hc1 : count.val = s1.details.length) (hc2 : count.val = s2.details.length) :
    ∃ b, status.details_iter_eq v1.input v2.input count = ok b ∧
      b = decide (s1.details = s2.details) :=
  ok_of_spec (details_iter_eq_spec v1 v2 s1 s2 h1 h2 count hc1 hc2)

/-- `status::DecodedStatus::eq`: real extracted wire-independent semantic equality. -/
theorem decodedstatus_eq_refines (v1 v2 : status.DecodedStatus) (s1 s2 : UStatus)
    (h1 : ViewRel v1 s1) (h2 : ViewRel v2 s2) :
    ∃ b, status.DecodedStatus.Insts.CoreCmpPartialEqDecodedStatus.eq v1 v2 = ok b ∧
      b = decide (s1 = s2) :=
  ok_of_spec (view_eq_spec v1 v2 s1 s2 h1 h2)

/-- `status::find_detail` -/
theorem find_detail_refines (bs : Slice U8) (offset : Usize) (s : UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    ∃ r, status.find_detail bs offset = ok r ∧
      (match r with
       | none => k = s.details.length
       | some (f, t) => f.val ≤ t.val ∧ t.val ≤ bs.length ∧ offset.val < t.val ∧
           s.details[k]? = some (absRange bs f.val t.val) ∧ CursorRel bs s (k + 1) t.val) :=
  ok_of_spec (find_detail_spec bs offset s k h)

/-- `status::next_detail` -/
theorem next_detail_refines (bs : Slice U8) (offset : Usize) (s : UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    ∃ r, status.next_detail bs offset = ok r ∧
      (match r with
       | none => k = s.details.length
       | some (d, t) => s.details[k]? = some (absBytes d) ∧ offset.val < t.val ∧
           CursorRel bs s (k + 1) t.val) :=
  ok_of_spec (next_detail_spec bs offset s k h)

/-- `status::DetailSource::next_at` on `&[u8]` -/
theorem detail_source_next_at_refines (bs : Slice U8) (offset : Usize) (s : UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    ∃ r, SharedASliceU8.Insts.Up_wire_protobuf_coreStatusDetailSourceSharedASliceU8.next_at
        bs offset = ok r ∧
      (match r with
       | none => k = s.details.length
       | some (d, t) => s.details[k]? = some (absBytes d) ∧ offset.val < t.val ∧
           CursorRel bs s (k + 1) t.val) :=
  ok_of_spec (next_detail_spec bs offset s k h)

/-- `status::signed_code` -/
theorem signed_code_refines (v : U64) :
    ∃ r, status.signed_code v = ok r ∧ r.map absI32 = Protobuf.int32? v.val :=
  ok_of_spec (signed_code_spec v)

/-- `status::read_any_field` -/
theorem read_any_field_refines (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    ∃ r, status.read_any_field field wt bs start = ok r ∧
      ((∀ L : Bytes, L = absBytes bs → endOut bs r = anyStep field.val wt.val (L.drop start.val)) ∧
      ∀ t, r = .Ok t → start.val ≤ t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_any_field_spec field wt bs start hs)
  exact ⟨r, h, fun L hL => hL ▸ h1, h2⟩

/-- `status::check_any` -/
theorem check_any_refines (bs : Slice U8) :
    ∃ r, status.check_any bs = ok r ∧ (unitOut r = anyValidGD (absBytes bs) ∧
      Agrees (unitOut r) (guard (Protobuf.anyValid (absBytes bs) = true))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (check_any_spec bs)
  exact ⟨r, h, hr, by rw [hr]; exact Messages.anyValidGD_agrees _⟩

/-- `status::read_code` -/
theorem read_code_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, status.read_code wt bs start = ok r ∧
      ((∀ L : Bytes, L = absBytes bs → codeOut bs r = codeStep wt.val (L.drop start.val)) ∧
      ∀ c t, r = .Ok (c, t) → start.val < t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_code_spec wt bs start hs)
  exact ⟨r, h, fun L hL => hL ▸ h1, h2⟩

/-- `status::read_detail` -/
theorem read_detail_refines (seen : status.StatusFields) (wt : U8) (bs : Slice U8)
    (start : Usize) (s : UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    ∃ r, status.read_detail seen wt bs start = ok r ∧
      StatusStepOut bs start.val r
        (do let (dbs, after) ← blockStep wt.val ((absBytes bs).drop start.val)
            anyValidGD dbs
            pure ({ s with details := s.details ++ [dbs] }, after)) :=
  ok_of_spec (read_detail_spec seen wt bs start s hs hrel hc)

/-- `status::read_status_field` -/
theorem read_status_field_refines (seen : status.StatusFields) (field : U32)
    (wt : U8) (bs : Slice U8) (start : Usize) (s : UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    ∃ r, status.read_status_field seen field wt bs start = ok r ∧
      StatusStepOut bs start.val r (statusStep s field.val wt.val ((absBytes bs).drop start.val)) :=
  ok_of_spec (read_status_field_spec seen field wt bs start s hs hrel hc)

/-- `status::read_fields` -/
theorem read_fields_refines (bs : Slice U8) :
    ∃ r, status.read_fields bs = ok r ∧
      (FieldsOut bs r (statusGD (absBytes bs)) ∧
      Agrees (statusGD (absBytes bs)) (Protobuf.status? (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (read_fields_spec bs)
  exact ⟨r, h, hr, Messages.statusGD_agrees _⟩

/-- `status::decode_status` -/
theorem decode_status_refines (bs : Slice U8) :
    ∃ r, status.decode_status bs = ok r ∧
      (StatusOut bs r (statusGD (absBytes bs)) ∧
      Agrees (statusGD (absBytes bs)) (Protobuf.status? (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decode_status_spec bs)
  exact ⟨r, h, hr, Messages.statusGD_agrees _⟩

/-- `status::sign_extend_i32`: matches 64-bit two's complement encoding for `Protobuf.int32Bytes`. -/
theorem sign_extend_i32_refines (raw : I32) :
    ∃ r, status.sign_extend_i32 raw = ok r ∧
      varint 10 r.val = Protobuf.int32Bytes (absI32 raw) := by
  obtain ⟨r, h, _, hv⟩ := ok_of_spec (sign_extend_i32_spec raw)
  exact ⟨r, h, hv⟩

/-- For a representable message, the code and message chunks are `Protobuf.status` without details. -/
theorem head_status (c : Int32) (t : Option String)
    (hv : textValid (t.map (fun s => s.toUTF8.toList)) = true) :
    codeChunk c ++ textChunk (t.map (fun s => s.toUTF8.toList)) =
      Protobuf.status { code := c, message := t } := by
  have h := status_chunks c t []
  rw [hv] at h
  simp only [List.all_nil, Bool.and_self, ↓reduceIte, List.flatMap_nil, List.append_nil] at h
  unfold writeStatusGD at h
  split at h
  · simpa using h.symm
  · cases h

/-- A message of `2^31` bytes or more is not representable, whatever the details. -/
theorem long_message (c : Int32) (t : Option String) (ds : List Bytes)
    (hv : textValid (t.map (fun s => s.toUTF8.toList)) = false) :
    Protobuf.writeStatus? { code := c, message := t, details := ds } = none := by
  cases t with
  | none => simp [textValid] at hv
  | some s =>
    have hsz : s.toUTF8.toList.length = s.toUTF8.size := by
      rw [byteArray_toList_eq_data, Array.length_toList]; rfl
    simp only [Option.map_some, textValid, hsz] at hv
    unfold Protobuf.writeStatus? Protobuf.statusRepresentable
    simp only [Option.all_some, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `status::head_len` -/
theorem head_len_refines (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (t : Option String) (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList)) :
    ∃ r, status.head_len code text = ok r ∧
      (match r with
       | .Ok n => n.val = (Protobuf.status { code := absCode code, message := t }).length
       | .Err e => e = .MessageTooLong ∧ ∀ ds : List Bytes,
           Protobuf.writeStatus? { code := absCode code, message := t, details := ds } = none) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (head_len_spec code text)
  refine ⟨r, h, ?_⟩
  rw [ht] at hr
  cases r with
  | Ok n => exact by rw [← head_status _ _ hr.1]; exact hr.2
  | Err e => exact ⟨hr.1, fun ds => long_message _ _ ds hr.2⟩

/-- A valid GD-1 detail is a valid `Protobuf.anyValid` envelope and its chunk is `Protobuf.block 26`. -/
theorem detail_block (d : Bytes) (hv : detailValid d = true) :
    Protobuf.anyValid d = true ∧ detailChunk d = Protobuf.block 26 d := by
  refine ⟨?_, by simpa using details_eq [d] (by simp [hv])⟩
  simp only [detailValid, Bool.and_eq_true] at hv
  apply Messages.anyValidGD_ok
  obtain ⟨h1, _⟩ := hv
  revert h1; cases anyValidGD d <;> simp [Messages.succeeded]

/-- `status::detail_len` -/
theorem detail_len_refines (detail : Slice U8) (index total : Usize) :
    ∃ r, status.detail_len detail index total = ok r ∧
      (match r with
       | .Ok n => Protobuf.anyValid (absBytes detail) = true ∧
           n.val = total.val + (Protobuf.block 26 (absBytes detail)).length
       | .Err .OutputTooSmall => Protobuf.anyValid (absBytes detail) = true ∧
           Usize.max < total.val + (Protobuf.block 26 (absBytes detail)).length
       | .Err .MessageTooLong => False
       | .Err (.DetailTooLong i) => i = index ∧ 2 ^ 31 ≤ detail.length
       | .Err (.InvalidDetail i e) => i = index ∧
           anyValidGD (absBytes detail) = .error (absErr e) ∧
           (e ≠ .GroupDepthExceeded → Protobuf.anyValid (absBytes detail) = false)
       | .Err .InvalidUtf8 => False) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (detail_len_spec detail index total)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok n =>
    obtain ⟨hv, hn⟩ := hr
    obtain ⟨h1, h2⟩ := detail_block _ hv
    exact ⟨h1, by rw [← h2]; exact hn⟩
  | Err e =>
    cases e with
    | OutputTooSmall =>
      obtain ⟨hv, hn⟩ := hr
      obtain ⟨h1, h2⟩ := detail_block _ hv
      exact ⟨h1, by rw [← h2]; exact hn⟩
    | MessageTooLong => exact hr
    | DetailTooLong i => exact hr
    | InvalidDetail i e =>
      refine ⟨hr.1, hr.2, fun hne => ?_⟩
      have ha := Messages.anyValidGD_agrees (absBytes detail)
      rw [hr.2] at ha
      have hf := ha (by cases e <;> simp_all [absErr])
      cases hv : Protobuf.anyValid (absBytes detail)
      · rfl
      · simp [hv, guard] at hf
    | InvalidUtf8 => exact hr

/-- `status::DetailSlice::detail_len_at` on `&[&[u8]]` -/
theorem detail_slice_detail_len_at_refines (details : Slice (Slice U8)) (index total : Usize) :
    ∃ r, Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.detail_len_at
        details index total = ok r ∧
      (match details.val[index.val]? with
       | none => r = .Ok total
       | some detail =>
         match r with
         | .Ok n => Protobuf.anyValid (absBytes detail) = true ∧
             n.val = total.val + (Protobuf.block 26 (absBytes detail)).length
         | .Err .OutputTooSmall => Protobuf.anyValid (absBytes detail) = true ∧
             Usize.max < total.val + (Protobuf.block 26 (absBytes detail)).length
         | .Err .MessageTooLong => False
         | .Err (.DetailTooLong i) => i = index ∧ 2 ^ 31 ≤ detail.length
         | .Err (.InvalidDetail i e) => i = index ∧
             anyValidGD (absBytes detail) = .error (absErr e) ∧
             (e ≠ .GroupDepthExceeded → Protobuf.anyValid (absBytes detail) = false)
         | .Err .InvalidUtf8 => False) := by
  unfold Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.detail_len_at
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  cases hget : details.val[index.val]? with
  | none => exact ⟨.Ok total, rfl, rfl⟩
  | some detail => exact detail_len_refines detail index total

/-- `status::measure_details`: real extracted loop measuring all status detail blocks. -/
theorem measure_details_refines (details : Slice (Slice U8)) (initial_total : Usize) :
    ∃ r, status.measure_details
        Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
        details (Slice.len details) initial_total = ok r ∧
      (match r with
       | .Ok n => (details.val.map absBytes).all detailValid = true ∧
           n.val = initial_total.val + ((details.val.map absBytes).flatMap (Protobuf.block 26)).length
       | .Err e => e ≠ .MessageTooLong ∧
           (e = .OutputTooSmall → Usize.max <
             initial_total.val + ((details.val.map absBytes).flatMap detailChunk).length) ∧
           (e ≠ .OutputTooSmall → (details.val.map absBytes).all detailValid = false)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (measure_details_spec details initial_total)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok n =>
    obtain ⟨hv, hn⟩ := hr
    exact ⟨hv, by rw [← details_eq _ hv]; exact hn⟩
  | Err e => exact hr

/-- `status::write_head` -/
theorem write_head_refines (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (out : Slice U8) :
    ∃ r, status.write_head code text out = ok r ∧
      (Emit (textValid (text.map absBytes)) out 0
        (codeChunk (absCode code) ++ textChunk (text.map absBytes)) r ∧
      ∀ t : Option String, text.map absBytes = t.map (fun s => s.toUTF8.toList) →
        textValid (text.map absBytes) = true →
        codeChunk (absCode code) ++ textChunk (text.map absBytes) =
          Protobuf.status { code := absCode code, message := t }) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (write_head_spec code text out)
  refine ⟨r, h, hr, fun t ht hv => ?_⟩
  rw [ht] at hv ⊢; exact head_status _ _ hv

/-- `status::write_detail` -/
theorem write_detail_refines (detail out : Slice U8) (offset : Usize) :
    ∃ r, status.write_detail detail out offset = ok r ∧
      (Emit (decide (detail.length < 2 ^ 31)) out offset.val (detailChunk (absBytes detail)) r ∧
      (detail.length < 2 ^ 31 → detailChunk (absBytes detail) = Protobuf.block 26 (absBytes detail))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (write_detail_spec detail out offset)
  exact ⟨r, h, hr, fun hl => block_eq 26 (absBytes detail) (by rw [absBytes_length]; exact hl)⟩

/-- `status::DetailSlice::write_detail_at` on `&[&[u8]]` -/
theorem detail_slice_write_detail_at_refines (details : Slice (Slice U8)) (index : Usize)
    (out : Slice U8) (offset : Usize) :
    ∃ r, Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.write_detail_at
        details index out offset = ok r ∧
      (match details.val[index.val]? with
       | none => r = (some offset, out)
       | some detail =>
         Emit (decide (detail.length < 2 ^ 31)) out offset.val (detailChunk (absBytes detail)) r ∧
         (detail.length < 2 ^ 31 → detailChunk (absBytes detail) = Protobuf.block 26 (absBytes detail))) := by
  unfold Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice.write_detail_at
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, Slice.getElem?_Usize_eq]
  cases hget : details.val[index.val]? with
  | none => exact ⟨(some offset, out), rfl, rfl⟩
  | some detail => exact write_detail_refines detail out offset

/-- `status::write_details`: real extracted loop writing all status detail blocks. -/
theorem write_details_refines (details : Slice (Slice U8)) (out : Slice U8) (offset : Usize)
    (hv : (details.val.map absBytes).all detailValid = true)
    (hfit : offset.val + ((details.val.map absBytes).flatMap (Protobuf.block 26)).length ≤ out.length) :
    ∃ r, status.write_details
        Shared0SliceShared1SliceU8.Insts.Up_wire_protobuf_coreStatusDetailSlice
        details (Slice.len details) out offset = ok r ∧
      (Emit true out offset.val ((details.val.map absBytes).flatMap (Protobuf.block 26)) r ∧
       r.1 ≠ none) := by
  have heq := details_eq (details.val.map absBytes) hv
  rw [← heq] at hfit ⊢
  exact ok_of_spec (write_details_spec details out offset hv hfit)

/-- `status::encode_status`: real extracted atomic `UStatus` encoder refined against `Protobuf.writeStatus?`. -/
theorem encode_status_refines (value : up_core.status.UStatus) (t : Option String)
    (ht : value.developer_message.map absBytes = t.map (fun s => s.toUTF8.toList))
    (out : Slice U8) :
    ∃ r, status.encode_status value out = ok r ∧
      AtomicOut (specStatus value.status_code t value.detail_payloads.val) out r :=
  ok_of_spec (encode_status_spec value t ht out)

/-! ## `codec.rs` (`up_core::WireCodec` implementations) -/

/-- `core::str::from_utf8` (`FunsExternal`): succeeds iff `Protobuf.string?` accepts the bytes. -/
theorem from_utf8_refines (bs : Slice U8) :
    ∃ r, core.str.converts.from_utf8 bs = ok r ∧
      (match r with
       | .Ok s => (s : Slice U8) = bs ∧ (Protobuf.string? (absBytes bs)).isSome = true
       | .Err _ => Protobuf.string? (absBytes bs) = none) := by
  unfold core.str.converts.from_utf8
  cases h : String.fromUTF8? ⟨(bs.val.map fun b => UInt8.ofNat b.val).toArray⟩ with
  | none =>
    exact ⟨.Err (), rfl, by simpa [Protobuf.string?, absBytes] using h⟩
  | some t =>
    exact ⟨.Ok bs, rfl, rfl, by simp [Protobuf.string?, absBytes, h]⟩

/-- `core::str::as_bytes` (`FunsExternal`): identity on UTF-8 byte slices. -/
theorem str_as_bytes_refines (s : Str) :
    ∃ b, core.str.Str.impl.as_bytes s = ok b ∧
      (b = (s : Slice U8) ∧ Protobuf.string? (absBytes b) = Protobuf.string? (absBytes (s : Slice U8))) :=
  ⟨(s : Slice U8), rfl, rfl, rfl⟩

/-- `codec::PROTOBUF_WIRE_FORMAT_ID`: matches `UPProtocol.Wires.Protobuf.encodingId` (`2`). -/
theorem protobuf_wire_format_id_refines :
    codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId :=
  protobuf_wire_format_id_spec

/-- `codec::ProtobufUuidCodec::clone` -/
theorem protobuf_uuid_codec_clone_refines (c : codec.ProtobufUuidCodec) :
    ∃ r, codec.ProtobufUuidCodec.Insts.CoreCloneClone.clone c = ok r ∧
      (codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.wire_format r =
        ok codec.PROTOBUF_WIRE_FORMAT_ID ∧
      codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId) :=
  ⟨c, rfl, rfl, protobuf_wire_format_id_spec⟩

/-- `codec::ProtobufUuidCodec::eq` -/
theorem protobuf_uuid_codec_eq_refines (a b : codec.ProtobufUuidCodec) :
    ∃ r, codec.ProtobufUuidCodec.Insts.CoreCmpPartialEqProtobufUuidCodec.eq a b = ok r ∧
      (r = decide (a = b) ∧ codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (protobuf_uuid_codec_eq_spec a b)
  exact ⟨r, h, hr, protobuf_wire_format_id_spec⟩

/-- `codec::ProtobufUuidCodec::wire_format` -/
theorem protobuf_uuid_codec_wire_format_refines (c : codec.ProtobufUuidCodec) :
    ∃ id, codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  ok_of_spec (protobuf_uuid_codec_wire_format_spec c)

/-- `codec::ProtobufUuidCodec::encode` -/
theorem protobuf_uuid_codec_encode_refines (c : codec.ProtobufUuidCodec)
    (msg : up_core.uuid.UUID) (out : Slice U8) :
    ∃ r, codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.encode c msg out = ok r ∧
      (if (absUuid msg).isV7 = true then
        match r with
        | (.Ok n, out') => n.val = (Protobuf.uuid (absUuid msg)).length ∧
            (Protobuf.uuid (absUuid msg)).length ≤ out.length ∧
            out'.length = out.length ∧ Splice out out' 0 (Protobuf.uuid (absUuid msg))
        | (.Err e, out') => absCode e = 8 ∧ out' = out ∧
            out.length < (Protobuf.uuid (absUuid msg)).length
       else
        ∃ e, r = (.Err e, out) ∧ absCode e = 3) :=
  ok_of_spec (protobuf_uuid_codec_encode_spec c msg out)

/-- `codec::ProtobufUuidCodec::decode_into` -/
theorem protobuf_uuid_codec_decode_into_refines (c : codec.ProtobufUuidCodec)
    (bytes : Slice U8) (out : up_core.uuid.UUID) :
    ∃ r, codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.decode_into c bytes out = ok r ∧
      (match r with
       | (.Ok _, decoded) =>
           Protobuf.uuid? (absBytes bytes) = some (absUuid decoded) ∧
           (absUuid decoded).isV7 = true
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8) ∧
           (∀ u, Protobuf.uuid? (absBytes bytes) = some u → u.isV7 = false ∨
             GD1.uuid? (absBytes bytes) = some none)) :=
  ok_of_spec (protobuf_uuid_codec_decode_into_spec c bytes out)

/-- `codec::OwnedStatus::clone` -/
theorem owned_status_clone_refines {CAP : Usize} (o : codec.OwnedStatus CAP) :
    ∃ r, codec.OwnedStatus.Insts.CoreCloneClone.clone o = ok r ∧
      (r = o ∧ ∀ s : UStatus, OwnedStatusRel r s ↔ OwnedStatusRel o s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (owned_status_clone_spec o)
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

/-- `codec::OwnedStatus::from_code` -/
theorem owned_status_from_code_refines (CAP : Usize) (c : up_core.status.UStatusCode) :
    ∃ o, codec.OwnedStatus.impl.from_code CAP c = ok o ∧
      OwnedStatusRel o { code := absCode c, message := none, details := [] } :=
  ok_of_spec (owned_status_from_code_spec CAP c)

/-- `codec::OwnedStatus::EMPTY` -/
theorem owned_status_empty_refines (CAP : Usize) :
    ∃ o, codec.OwnedStatus.impl.EMPTY CAP = ok o ∧
      OwnedStatusRel o { code := 0, message := none, details := [] } :=
  ok_of_spec (owned_status_empty_spec CAP)

/-- `codec::OwnedStatus::with_message` -/
theorem owned_status_with_message_refines (CAP : Usize) (c : up_core.status.UStatusCode)
    (text : Option Str) (t : Option String)
    (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList)) :
    ∃ r, codec.OwnedStatus.impl.with_message CAP c text = ok r ∧
      (match r with
       | .Ok o => OwnedStatusRel o { code := absCode c, message := t, details := [] }
       | .Err e => absCode e = 8 ∧
           ∃ s, t = some s ∧ CAP.val < s.toUTF8.toList.length) :=
  ok_of_spec (owned_status_with_message_spec CAP c text t ht)

/-- `codec::OwnedStatus::code` -/
theorem owned_status_code_refines {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    ∃ c, codec.OwnedStatus.impl.code o = ok c ∧ (c = o.code ∧ absCode c = s.code) :=
  ok_of_spec (owned_status_code_spec o s h)

/-- `codec::OwnedStatus::message_bytes` -/
theorem owned_status_message_bytes_refines {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    ∃ m, codec.OwnedStatus.impl.message_bytes o = ok m ∧
      m.map absBytes = s.message.map (fun t => t.toUTF8.toList) :=
  ok_of_spec (owned_status_message_bytes_spec o s h)

/-- `codec::OwnedStatus::message` -/
theorem owned_status_message_refines {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    ∃ m, codec.OwnedStatus.impl.message o = ok m ∧
      m.map absBytes = s.message.map (fun t => t.toUTF8.toList) :=
  ok_of_spec (owned_status_message_spec o s h)

/-- `codec::OwnedStatus::as_status` -/
theorem owned_status_as_status_refines {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    ∃ u, codec.OwnedStatus.impl.as_status o = ok u ∧
      (absCode u.status_code = s.code ∧
       u.developer_message.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
       u.detail_payloads.val = []) :=
  ok_of_spec (owned_status_as_status_spec o s h)

/-- `codec::OwnedStatus::eq` -/
theorem owned_status_eq_refines {CAP : Usize} (o1 o2 : codec.OwnedStatus CAP) (s1 s2 : UStatus)
    (h1 : OwnedStatusRel o1 s1) (h2 : OwnedStatusRel o2 s2) :
    ∃ b, codec.OwnedStatus.Insts.CoreCmpPartialEqOwnedStatus.eq o1 o2 = ok b ∧
      b = decide (s1 = s2) :=
  ok_of_spec (owned_status_eq_spec o1 o2 s1 s2 h1 h2)

/-- `codec::ProtobufStatusCodec::clone` -/
theorem protobuf_status_codec_clone_refines {CAP : Usize} (c : codec.ProtobufStatusCodec CAP) :
    ∃ r, codec.ProtobufStatusCodec.Insts.CoreCloneClone.clone c = ok r ∧
      (codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.wire_format r =
        ok codec.PROTOBUF_WIRE_FORMAT_ID ∧
      codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId) :=
  ⟨c, rfl, rfl, protobuf_wire_format_id_spec⟩

/-- `codec::ProtobufStatusCodec::eq` -/
theorem protobuf_status_codec_eq_refines {CAP : Usize} (a b : codec.ProtobufStatusCodec CAP) :
    ∃ r, codec.ProtobufStatusCodec.Insts.CoreCmpPartialEqProtobufStatusCodec.eq a b = ok r ∧
      (r = decide (a = b) ∧ codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (protobuf_status_codec_eq_spec a b)
  exact ⟨r, h, hr, protobuf_wire_format_id_spec⟩

/-- `codec::ProtobufStatusCodec::wire_format` -/
theorem protobuf_status_codec_wire_format_refines {CAP : Usize} (c : codec.ProtobufStatusCodec CAP) :
    ∃ id, codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  ok_of_spec (protobuf_status_codec_wire_format_spec c)

/-- `codec::ProtobufStatusCodec::encode` -/
theorem protobuf_status_codec_encode_refines {CAP : Usize} (c : codec.ProtobufStatusCodec CAP)
    (msg : codec.OwnedStatus CAP) (s : UStatus) (h : OwnedStatusRel msg s) (out : Slice U8) :
    ∃ r, codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.encode c msg out = ok r ∧
      (match r with
       | (.Ok n, out') => ∃ bs, writeStatusGD s = some bs ∧ Protobuf.writeStatus? s = some bs ∧
           n.val = bs.length ∧ out'.length = out.length ∧ Splice out out' 0 bs
       | (.Err e, out') => out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (absCode e = 8 → ∀ bs, writeStatusGD s = some bs → out.length < bs.length) ∧
           (absCode e ≠ 8 → writeStatusGD s = none)) :=
  ok_of_spec (protobuf_status_codec_encode_spec c msg s h out)

/-- `codec::ProtobufStatusCodec::decode_into` -/
theorem protobuf_status_codec_decode_into_refines {CAP : Usize} (c : codec.ProtobufStatusCodec CAP)
    (bytes : Slice U8) (out : codec.OwnedStatus CAP) :
    ∃ r, codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.decode_into c bytes out = ok r ∧
      (match r with
       | (.Ok _, out') => ∃ s, statusGD (absBytes bytes) = .ok s ∧
           Protobuf.status? (absBytes bytes) = some s ∧ OwnedStatusRel out' s
       | (.Err e, out') => out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (∀ s, statusGD (absBytes bytes) = .ok s →
             s.details ≠ [] ∨ ∃ t, s.message = some t ∧ CAP.val < t.toUTF8.toList.length)) :=
  ok_of_spec (protobuf_status_codec_decode_into_spec c bytes out)

/-! ## `up-core::uri` items -/

/-- `up_core::uri::MAX_AUTHORITY_LEN` -/
theorem max_authority_len_refines :
    ∃ m, up_core.uri.MAX_AUTHORITY_LEN = m ∧
      (m.val = 128 ∧ ∀ s : UUri, s.authorityName.toUTF8.toList.length ≤ m.val →
        (Protobuf.uri s).length ≤ 146) :=
  ⟨_, rfl, max_authority_len_val, fun s hs => max_uuri_len_spec.2.1 s (by rw [max_authority_len_val] at hs; exact hs)⟩

/-- `up_core::uri::byte_or` -/
theorem byte_or_refines (bs : Slice U8) (index : Usize) (fallback : U8) :
    ∃ r, up_core.uri.byte_or bs index fallback = ok r ∧
      ((r = if h : index.val < bs.length then bs.val[index.val]'h else fallback) ∧
      UInt8.ofNat r.val = (absBytes bs).getD index.val (UInt8.ofNat fallback.val)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (byte_or_spec bs index fallback)
  refine ⟨r, h, hr, ?_⟩
  subst hr
  by_cases hi : index.val < bs.length
  · have hi' : index.val < (absBytes bs).length := by rw [absBytes_length]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp only [hi, ↓reduceDIte, Option.getD_some, absBytes, List.getElem_map]
  · have hi' : (absBytes bs).length ≤ index.val := by rw [absBytes_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
    simp only [hi, ↓reduceDIte, Option.getD_none]

/-- `up_core::uri::write_byte` -/
theorem write_byte_refines {N : Usize} (buf : Array U8 N) (index : Usize) (value : U8) :
    ∃ r, up_core.uri.write_byte buf index value = ok r ∧
      (if index.val < N.val then
        r.1 = true ∧ r.2.val = buf.val.set index.val value ∧
        (absArr r.2 : Bytes) = (absArr buf).set index.val (toByte value)
      else
        r.1 = false ∧ r.2 = buf ∧ (absArr r.2 : Bytes) = absArr buf) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (write_byte_spec buf index value)
  refine ⟨r, h, ?_⟩
  by_cases hi : index.val < N.val
  · simp only [hi, ↓reduceIte] at hr ⊢
    exact ⟨hr.1, hr.2, by simp [absArr, toByte, hr.2, List.map_set]⟩
  · simp only [hi, ↓reduceIte] at hr ⊢
    exact ⟨hr.1, hr.2, by rw [hr.2]⟩

/-- `up_core::uri::authority::is_utf8_cont` -/
theorem up_core_is_utf8_cont_refines (b : U8) :
    ∃ r, up_core.uri.authority.is_utf8_cont b = ok r ∧
      (r = (toUInt8 b).isUTF8ContinuationByte ∧ (r = true → Protobuf.string? [toUInt8 b] = none)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (up_core_is_utf8_cont_spec b)
  exact ⟨r, h, hr, fun ht => continuation_byte_invalid_utf8 b (by rw [← hr]; exact ht)⟩

/-- `up_core::uri::authority::is_valid_utf8_range` -/
theorem up_core_is_valid_utf8_range_refines (bs : Slice U8) (start stop : Usize) :
    ∃ r, up_core.uri.authority.is_valid_utf8_range bs start stop = ok r ∧
      r = (decide (start.val ≤ stop.val ∧ stop.val ≤ bs.length) &&
        (Protobuf.string? (absRange bs start.val stop.val)).isSome) :=
  ok_of_spec (up_core_is_valid_utf8_range_spec bs start stop)

/-- `up_core::uri::authority::is_valid_utf8` -/
theorem up_core_is_valid_utf8_refines (bs : Slice U8) :
    ∃ r, up_core.uri.authority.is_valid_utf8 bs = ok r ∧
      r = (Protobuf.string? (absBytes bs)).isSome :=
  ok_of_spec (up_core_is_valid_utf8_spec bs)

/-- `up_core::uri::authority::copy_authority_range` -/
theorem copy_authority_range_refines (bs : Slice U8) (start stop : Usize) :
    ∃ r, up_core.uri.authority.copy_authority_range bs start stop = ok r ∧
      (if start.val > stop.val ∨ stop.val > bs.length then
        r = .Err .InvalidSyntax
      else if stop.val - start.val > 128 then
        r = .Err .AuthorityTooLong
      else
        ∃ a, r = .Ok a ∧ a.byte_len.val = stop.val - start.val ∧
          (absArr a.octets).take a.byte_len.val = absRange bs start.val stop.val ∧
          ∀ s : String, Protobuf.string? (absRange bs start.val stop.val) = some s →
            (absArr a.octets).take a.byte_len.val = s.toUTF8.toList) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (copy_authority_range_spec bs start stop)
  refine ⟨r, h, ?_⟩
  split at hr
  · rename_i h1; simp only [h1, ↓reduceIte]; exact hr
  · rename_i h1; simp only [h1, ↓reduceIte]
    split at hr
    · rename_i h2; simp only [h2, ↓reduceIte]; exact hr
    · rename_i h2; simp only [h2, ↓reduceIte]
      obtain ⟨a, ha, hl, hb⟩ := hr
      exact ⟨a, ha, hl, hb, fun s hs => by rw [hb, string?_toUTF8 hs]⟩

/-- `up_core::uri::authority::AuthorityName::empty` -/
theorem authority_empty_refines :
    ∃ a, up_core.uri.authority.AuthorityName.impl.empty = ok a ∧
      (a.byte_len.val = 0 ∧ (absArr a.octets).take a.byte_len.val = "".toUTF8.toList ∧
       Protobuf.string? ((absArr a.octets).take a.byte_len.val) = some "") := by
  obtain ⟨a, h, h0, hb⟩ := ok_of_spec authority_empty_spec
  refine ⟨a, h, h0, ?_, ?_⟩
  · rw [hb, byteArray_toList_eq_data]; rfl
  · rw [hb]; decide

/-- `up_core::uri::authority::AuthorityName::from_utf8_bytes` -/
theorem authority_from_utf8_bytes_refines (bs : Slice U8) :
    ∃ r, up_core.uri.authority.AuthorityName.impl.from_utf8_bytes bs = ok r ∧
      (match Protobuf.string? (absBytes bs) with
       | none => r = .Err .InvalidUtf8
       | some s =>
         if bs.length ≤ 128 then
           ∃ a, r = .Ok a ∧ a.byte_len.val = bs.length ∧
             (absArr a.octets).take a.byte_len.val = s.toUTF8.toList
         else r = .Err .AuthorityTooLong) :=
  ok_of_spec (authority_from_utf8_bytes_spec bs)

/-- `up_core::uri::authority::AuthorityName::as_bytes` -/
theorem authority_as_bytes_refines (a : up_core.uri.AuthorityName) :
    ∃ r, up_core.uri.authority.AuthorityName.impl.as_bytes a = ok r ∧
      (if a.byte_len.val ≤ 128 then
        absBytes r = (absArr a.octets).take a.byte_len.val ∧ r.length = a.byte_len.val ∧
        ∀ s : String, (absArr a.octets).take a.byte_len.val = s.toUTF8.toList →
          Protobuf.string? (absBytes r) = some s
      else absBytes r = [] ∧ Protobuf.string? (absBytes r) = some "") := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (authority_as_bytes_spec a)
  refine ⟨r, h, ?_⟩
  by_cases hle : a.byte_len.val ≤ 128
  · simp only [hle, ↓reduceIte] at hr ⊢
    exact ⟨hr.1, hr.2, fun s hs => by rw [hr.1, hs, string?_eq]; exact fromUTF8?_toUTF8_toList s⟩
  · simp only [hle, ↓reduceIte] at hr ⊢
    exact ⟨hr, by rw [hr]; decide⟩

/-- `up_core::uri::EntityId::from_packed` -/
theorem entity_id_from_packed_refines (packed : U32) :
    ∃ e, up_core.uri.EntityId.impl.from_packed packed = ok e ∧
      (e.packed = packed ∧
       ∀ (host : String) (maj : Fin 256) (res : Fin 65536),
         (UUri.fromFields? host (e.packed.val % 65536) (e.packed.val / 65536) maj.val res.val).isSome = true) := by
  obtain ⟨e, h, he⟩ := ok_of_spec (entity_id_from_packed_spec packed)
  refine ⟨e, h, he, fun host maj res => ?_⟩
  have hp : packed.val < 2 ^ 32 := by have := packed.hBounds; simpa [u32_size] using this
  have h1 : e.packed.val % 65536 < 65536 := by rw [he]; omega
  have h2 : e.packed.val / 65536 < 65536 := by rw [he]; omega
  simp [UUri.fromFields?, h1, h2, maj.isLt, res.isLt]

/-- `up_core::uri::EntityId::from_parts` -/
theorem entity_id_from_parts_refines (type_id instance_id : U16) :
    ∃ e, up_core.uri.EntityId.impl.from_parts type_id instance_id = ok e ∧
      (e.packed.val = type_id.val + 65536 * instance_id.val ∧
       e.packed.val % 65536 = type_id.val ∧
       e.packed.val / 65536 = instance_id.val ∧
       ∀ (host : String) (maj : Fin 256) (res : Fin 65536),
         UUri.fromFields? host (e.packed.val % 65536) (e.packed.val / 65536) maj.val res.val =
           UUri.fromFields? host type_id.val instance_id.val maj.val res.val) := by
  obtain ⟨e, h, h1, h2, h3⟩ := ok_of_spec (entity_id_from_parts_spec type_id instance_id)
  exact ⟨e, h, h1, h2, h3, fun _ _ _ => by rw [h2, h3]⟩

/-- `up_core::uri::EntityId::type_id` -/
theorem entity_id_type_id_refines (e : up_core.uri.EntityId) :
    ∃ r, up_core.uri.EntityId.impl.type_id e = ok r ∧
      (r.val = e.packed.val % 65536 ∧
       ∀ (s : UUri) (u : up_core.uri.UUri), u.entity_field = e → UUriRel u s → r.val = s.typeId.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (entity_id_type_id_spec e)
  exact ⟨r, h, hr, fun s u hu hrel => by rw [hr, ← hu, hrel.type_id]⟩

/-- `up_core::uri::EntityId::instance_id` -/
theorem entity_id_instance_id_refines (e : up_core.uri.EntityId) :
    ∃ r, up_core.uri.EntityId.impl.instance_id e = ok r ∧
      (r.val = e.packed.val / 65536 ∧
       ∀ (s : UUri) (u : up_core.uri.UUri), u.entity_field = e → UUriRel u s → r.val = s.instanceId.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (entity_id_instance_id_spec e)
  exact ⟨r, h, hr, fun s u hu hrel => by rw [hr, ← hu, hrel.instance_id]⟩

/-- `up_core::uri::UUri::from_packed_fields` -/
theorem uuri_from_packed_fields_refines (a : up_core.uri.AuthorityName) (e : up_core.uri.EntityId)
    (m : U8) (r : U16) (host : String) (hab : a.byte_len.val ≤ 128)
    (hbytes : (absArr a.octets).take a.byte_len.val = host.toUTF8.toList) :
    ∃ u, up_core.uri.UUri.impl.from_packed_fields a e m r = ok u ∧
      (u.authority_field = a ∧ u.entity_field = e ∧ u.major_field = m ∧ u.resource_field = r ∧
       ∃ s : UUri,
         UUri.fromFields? host (e.packed.val % 65536) (e.packed.val / 65536) m.val r.val = some s ∧
         UUriRel u s) := by
  obtain ⟨u, h, hua, hue, hum, hur⟩ := ok_of_spec (uuri_from_packed_fields_spec a e m r)
  have hep : e.packed.val < 2 ^ 32 := by have := e.packed.hBounds; simpa [u32_size] using this
  have hm : m.val < 256 := by have := m.hBounds; simpa [u8_size] using this
  have hr16 : r.val < 65536 := by have := r.hBounds; simpa [u16_size] using this
  let s : UUri := ⟨host, ⟨e.packed.val % 65536, by omega⟩, ⟨e.packed.val / 65536, by omega⟩,
    ⟨m.val, hm⟩, ⟨r.val, hr16⟩⟩
  refine ⟨u, h, hua, hue, hum, hur, s, ?_, ?_⟩
  · simp only [UUri.fromFields?, show e.packed.val % 65536 < 65536 by omega,
      show e.packed.val / 65536 < 65536 by omega, hm, hr16, and_self, ↓reduceDIte]
    rfl
  · exact ⟨by rw [hua]; exact hab, by rw [hua]; exact hbytes,
      by rw [hue], by rw [hue], by rw [hum], by rw [hur]⟩

/-- `up_core::uri::UUri::authority_bytes` -/
theorem uuri_authority_bytes_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ r, up_core.uri.UUri.impl.authority_bytes u = ok r ∧
      (absBytes r = s.authorityName.toUTF8.toList ∧ r.length ≤ 128) :=
  ok_of_spec (uuri_authority_bytes_spec u s h)

/-- `up_core::uri::UUri::uentity_type_id` -/
theorem uuri_type_id_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ r, up_core.uri.UUri.impl.uentity_type_id u = ok r ∧ r.val = s.typeId.val :=
  ok_of_spec (uuri_type_id_spec u s h)

/-- `up_core::uri::UUri::uentity_instance_id` -/
theorem uuri_instance_id_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ r, up_core.uri.UUri.impl.uentity_instance_id u = ok r ∧ r.val = s.instanceId.val :=
  ok_of_spec (uuri_instance_id_spec u s h)

/-- `up_core::uri::UUri::uentity_major_version` -/
theorem uuri_major_version_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ r, up_core.uri.UUri.impl.uentity_major_version u = ok r ∧ r.val = s.major.val :=
  ok_of_spec (uuri_major_version_spec u s h)

/-- `up_core::uri::UUri::resource_id` -/
theorem uuri_resource_id_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ r, up_core.uri.UUri.impl.resource_id u = ok r ∧ r.val = s.resourceId.val :=
  ok_of_spec (uuri_resource_id_spec u s h)

/-! ## `uri.rs` (`UUri` protobuf codec and `UriDescriptor`) -/

/-- `uri::MAX_UURI_LEN` -/
theorem max_uuri_len_refines :
    ∃ m, uri.MAX_UURI_LEN = m ∧
      (∀ s : UUri, s.authorityName.toUTF8.toList.length ≤ 128 → (Protobuf.uri s).length ≤ m.val) ∧
      ∃ s : UUri, s.authorityName.toUTF8.toList.length ≤ 128 ∧ (Protobuf.uri s).length = m.val := by
  obtain ⟨hm, hle, hex⟩ := max_uuri_len_spec
  exact ⟨_, rfl, fun s hs => by rw [hm]; exact hle s hs,
    by obtain ⟨s, hs, hl⟩ := hex; exact ⟨s, hs, by rw [hm]; exact hl⟩⟩

/-- `uri::AUTHORITY_KEY` -/
theorem authority_key_refines :
    ∃ k, uri.AUTHORITY_KEY = k ∧
      ∀ s : UUri, s.authorityName ≠ "" → (Protobuf.uri s).head? = some (toByte k) :=
  ⟨_, rfl, fun s h => by simp [authority_key_eq, toByte, Protobuf.uri, Protobuf.block, h]⟩

/-- `uri::TYPE_ID_KEY` -/
theorem type_id_key_refines :
    ∃ k, uri.TYPE_ID_KEY = k ∧
      ∀ s : UUri, s.authorityName = "" → s.typeId.val ≠ 0 →
        (Protobuf.uri s).head? = some (toByte k) :=
  ⟨_, rfl, fun s ha ht => by simp [type_id_key_eq, toByte, Protobuf.uri, Protobuf.scalar, ha, ht]⟩

/-- `uri::INSTANCE_ID_KEY` -/
theorem instance_id_key_refines :
    ∃ k, uri.INSTANCE_ID_KEY = k ∧
      ∀ s : UUri, s.authorityName = "" → s.typeId.val = 0 → s.instanceId.val ≠ 0 →
        (Protobuf.uri s).head? = some (toByte k) :=
  ⟨_, rfl, fun s ha ht hi => by
    simp [instance_id_key_eq, toByte, Protobuf.uri, Protobuf.scalar, ha, ht, hi]⟩

/-- `uri::MAJOR_VERSION_KEY` -/
theorem major_version_key_refines :
    ∃ k, uri.MAJOR_VERSION_KEY = k ∧
      ∀ s : UUri, s.authorityName = "" → s.typeId.val = 0 → s.instanceId.val = 0 → s.major.val ≠ 0 →
        (Protobuf.uri s).head? = some (toByte k) :=
  ⟨_, rfl, fun s ha ht hi hm => by
    simp [major_version_key_eq, toByte, Protobuf.uri, Protobuf.scalar, ha, ht, hi, hm]⟩

/-- `uri::RESOURCE_ID_KEY` -/
theorem resource_id_key_refines :
    ∃ k, uri.RESOURCE_ID_KEY = k ∧
      ∀ s : UUri, s.authorityName = "" → s.typeId.val = 0 → s.instanceId.val = 0 →
        s.major.val = 0 → s.resourceId.val ≠ 0 → (Protobuf.uri s).head? = some (toByte k) :=
  ⟨_, rfl, fun s ha ht hi hm hr => by
    simp [resource_id_key_eq, toByte, Protobuf.uri, Protobuf.scalar, ha, ht, hi, hm, hr]⟩

/-- `uri::UriDescriptor::clone` -/
theorem uri_descriptor_clone_refines (d : uri.UriDescriptor) :
    ∃ r, uri.UriDescriptor.Insts.CoreCloneClone.clone d = ok r ∧
      (r = d ∧ ∀ bs : Bytes, Protobuf.uri? (absDesc r) bs = Protobuf.uri? (absDesc d) bs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (uri_descriptor_clone_spec d)
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

/-- `uri::UriDescriptor::eq` -/
theorem uri_descriptor_eq_refines (a b : uri.UriDescriptor) :
    ∃ r, uri.UriDescriptor.Insts.CoreCmpPartialEqUriDescriptor.eq a b = ok r ∧
      r = decide (absDesc a = absDesc b) :=
  ok_of_spec (uri_descriptor_eq_spec a b)

/-- `uri::UriDescriptor::is_known_numeric_field` -/
theorem is_known_numeric_field_refines (d : uri.UriDescriptor) (field : U32) :
    ∃ b, uri.UriDescriptor.impl.is_known_numeric_field d field = ok b ∧
      b = Protobuf.knownUriNumeric (some (absDesc d)) field.val :=
  ok_of_spec (is_known_numeric_field_spec d field)

/-- `uri::UriDescriptor::numeric_limit` -/
theorem numeric_limit_refines (d : uri.UriDescriptor) (field : U32) :
    ∃ lim, uri.UriDescriptor.impl.numeric_limit d field = ok lim ∧
      lim.val = Protobuf.limit (absDesc d) (field.val * 8) :=
  ok_of_spec (numeric_limit_spec d field)

/-- `uri::UriFields::clone` -/
theorem uri_fields_clone_refines (f : uri.UriFields) :
    ∃ r, uri.UriFields.Insts.CoreCloneClone.clone f = ok r ∧
      (r = f ∧ ∀ d bs sf, UriFieldsRel d bs r sf ↔ UriFieldsRel d bs f sf) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (uri_fields_clone_spec f)
  exact ⟨r, h, hr, fun _ _ _ => by rw [hr]⟩

/-- `uri::low_u16` -/
theorem low_u16_refines (v : U32) :
    ∃ r, uri.low_u16 v = ok r ∧
      (r.val = v.val % 65536 ∧ (v.val < Protobuf.limit .current 16 → r.val = v.val)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (low_u16_spec v)
  refine ⟨r, h, hr, fun hlt => ?_⟩
  rw [hr]; exact Nat.mod_eq_of_lt hlt

/-- `uri::low_u8_of_u32` -/
theorem low_u8_of_u32_refines (v : U32) :
    ∃ r, uri.low_u8_of_u32 v = ok r ∧
      (r.val = v.val % 256 ∧ (v.val < Protobuf.limit .current 32 → r.val = v.val)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (low_u8_of_u32_spec v)
  refine ⟨r, h, hr, fun hlt => ?_⟩
  rw [hr]; exact Nat.mod_eq_of_lt hlt

/-- `uri::scalar_len` -/
theorem scalar_len_refines (v : U64) (hv : v.val < 2 ^ 35) :
    ∃ n, uri.scalar_len v = ok n ∧
      ∀ key : UInt8, n.val = (Protobuf.scalar key v.val).length ∧ n.val ≤ 6 :=
  ok_of_spec (scalar_len_spec v hv)

/-- `uri::put_scalar` -/
theorem put_scalar_refines (out : Slice U8) (offset : Usize) (key : U8) (v : U64)
    (hoff : offset.val ≤ out.length) (hv : v.val < 2 ^ 35) :
    ∃ r, uri.put_scalar out offset key v = ok r ∧
      Wrote out offset.val (Protobuf.scalar (toByte key) v.val) r :=
  ok_of_spec (put_scalar_spec out offset key v hoff hv)

/-- `uri::encoded_uuri_len` -/
theorem encoded_uuri_len_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) :
    ∃ o, uri.encoded_uuri_len u = ok o ∧
      (∃ n, o = some n ∧ n.val = (Protobuf.uri s).length ∧ n.val ≤ 146) :=
  ok_of_spec (encoded_uuri_len_spec u s h)

/-- `uri::write_uuri` -/
theorem write_uuri_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) (out : Slice U8) :
    ∃ r, uri.write_uuri u out = ok r ∧ Emit true out 0 (Protobuf.uri s) r :=
  ok_of_spec (write_uuri_spec u s h out)

/-- `uri::encode_uuri` -/
theorem encode_uuri_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) (out : Slice U8) :
    ∃ r, uri.encode_uuri u out = ok r ∧
      (match r with
       | (.Ok n, out') =>
           n.val = (Protobuf.uri s).length ∧ (Protobuf.uri s).length ≤ out.length ∧
           out'.length = out.length ∧ Splice out out' 0 (Protobuf.uri s)
       | (.Err e, out') =>
           e = .OutputTooSmall ∧ out' = out ∧ out.length < (Protobuf.uri s).length) :=
  ok_of_spec (encode_uuri_spec u s h out)

/-- `uri::read_uri_scalar` -/
theorem read_uri_scalar_refines (d : uri.UriDescriptor) (field : U32) (wt : U8)
    (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, uri.read_uri_scalar d field wt bs start = ok r ∧
      (scalarOut bs r = uriScalarGD (absDesc d) field.val wt.val ((absBytes bs).drop start.val) ∧
       r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧ r ≠ .Err .GroupDepthExceeded ∧
       ∀ v t, r = .Ok (v, t) →
         start.val < t.val ∧ t.val ≤ bs.length ∧ v.val < Protobuf.limit (absDesc d) (field.val * 8)) :=
  ok_of_spec (read_uri_scalar_spec d field wt bs start hs)

/-- `uri::read_uri_field` -/
theorem read_uri_field_refines (d : uri.UriDescriptor) (seen : uri.UriFields)
    (field : U32) (wt : U8) (bs : Slice U8) (start : Usize) (f : Protobuf.Fields)
    (hs : start.val ≤ bs.length) (hrel : UriFieldsRel (absDesc d) bs seen f) :
    ∃ r, uri.read_uri_field d seen field wt bs start = ok r ∧
      UriStepOut (absDesc d) bs start.val r
        (uriFieldStep (absDesc d) f field.val wt.val ((absBytes bs).drop start.val)) :=
  ok_of_spec (read_uri_field_spec d seen field wt bs start f hs hrel)

/-- `uri::read_uri_fields` -/
theorem read_uri_fields_refines (d : uri.UriDescriptor) (bs : Slice U8) :
    ∃ r, uri.read_uri_fields d bs = ok r ∧
      (UriFieldsOut (absDesc d) bs r (fieldsGD (absDesc d) bs.length {} (absBytes bs)) ∧
       Agrees (fieldsGD (absDesc d) bs.length {} (absBytes bs))
         (Protobuf.fields? (some (absDesc d)) bs.length {} (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (read_uri_fields_spec d bs)
  refine ⟨r, h, hr, ?_⟩
  have hag := fieldsGD_agrees (absDesc d) bs.length {} (absBytes bs)
  exact hag

/-- `uri::build_authority` -/
theorem build_authority_refines (bs : Slice U8) (span : Usize × Usize) (host : String)
    (hb : span.1.val ≤ span.2.val ∧ span.2.val ≤ bs.length)
    (hbytes : absRange bs span.1.val span.2.val = host.toUTF8.toList) :
    ∃ r, uri.build_authority bs span = ok r ∧
      (if host.toUTF8.toList.length ≤ 128 then
        ∃ a, r = .Ok a ∧ a.byte_len.val ≤ 128 ∧
          (absArr a.octets).take a.byte_len.val = host.toUTF8.toList ∧
          Protobuf.string? ((absArr a.octets).take a.byte_len.val) = some host
      else r = .Err .AuthorityTooLong) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (build_authority_spec bs span host hb hbytes)
  refine ⟨r, h, ?_⟩
  by_cases hle : host.toUTF8.toList.length ≤ 128
  · simp only [hle, ↓reduceIte] at hr ⊢
    obtain ⟨a, ha, hal, hab⟩ := hr
    exact ⟨a, ha, hal, hab, by rw [hab, string?_eq]; exact fromUTF8?_toUTF8_toList host⟩
  · simp only [hle, ↓reduceIte] at hr ⊢; exact hr

/-- `uri::convert_uri_fields` -/
theorem convert_uri_fields_refines (d : uri.UriDescriptor) (bs : Slice U8)
    (rf : uri.UriFields) (f : Protobuf.Fields) (hrel : UriFieldsRel (absDesc d) bs rf f) :
    ∃ r, uri.convert_uri_fields d bs rf = ok r ∧
      (match Protobuf.convert? (absDesc d) f with
       | none => r = .Err .Malformed
       | some s =>
         if s.authorityName.toUTF8.toList.length ≤ 128 then
           ∃ u, r = .Ok u ∧ UUriRel u s
         else r = .Err .AuthorityTooLong) :=
  ok_of_spec (convert_uri_fields_spec d bs rf f hrel)

/-- `uri::decode_uuri` -/
theorem decode_uuri_refines (d : uri.UriDescriptor) (bs : Slice U8) :
    ∃ r, uri.decode_uuri d bs = ok r ∧
      ((∀ u, r = .Ok u → ∃ s, uriGD (absDesc d) (absBytes bs) = .ok s ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = some s ∧ UUriRel u s) ∧
      (r = .Err .AuthorityTooLong → ∃ s, uriGD (absDesc d) (absBytes bs) = .ok s ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = some s ∧ 128 < s.authorityName.toUTF8.toList.length) ∧
      (r = .Err .Malformed → uriGD (absDesc d) (absBytes bs) = .error .malformed ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .OutOfRange → uriGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
        Protobuf.uri? (absDesc d) (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → uriGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
      r ≠ .Err .InvalidUuid) :=
  ok_of_spec (decode_uuri_spec d bs)

/-! ## `codec.rs` (`ProtobufUUriCodec`) -/

/-- `codec::ProtobufUUriCodec::clone` -/
theorem protobuf_uuri_codec_clone_refines (c : codec.ProtobufUUriCodec) :
    ∃ r, codec.ProtobufUUriCodec.Insts.CoreCloneClone.clone c = ok r ∧
      (r = c ∧ ∀ bs : Bytes, Protobuf.uri? (absDesc r.descriptor) bs = Protobuf.uri? (absDesc c.descriptor) bs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (protobuf_uuri_codec_clone_spec c)
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

/-- `codec::ProtobufUUriCodec::new` -/
theorem protobuf_uuri_codec_new_refines (d : uri.UriDescriptor) :
    ∃ c, codec.ProtobufUUriCodec.impl.new d = ok c ∧
      (c.descriptor = d ∧ ∀ bs : Bytes, Protobuf.uri? (absDesc c.descriptor) bs = Protobuf.uri? (absDesc d) bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_uuri_codec_new_spec d)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufUUriCodec::CURRENT` -/
theorem protobuf_uuri_codec_current_refines :
    ∃ c, codec.ProtobufUUriCodec.impl.CURRENT = ok c ∧
      (absDesc c.descriptor = .current ∧
       ∀ bs : Bytes, Protobuf.uri? (absDesc c.descriptor) bs = Protobuf.uri? .current bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec protobuf_uuri_codec_current_spec
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufUUriCodec::PACKED_ADAPTER` -/
theorem protobuf_uuri_codec_packed_adapter_refines :
    ∃ c, codec.ProtobufUUriCodec.impl.PACKED_ADAPTER = ok c ∧
      (absDesc c.descriptor = .packedAdapter ∧
       ∀ bs : Bytes, Protobuf.uri? (absDesc c.descriptor) bs = Protobuf.uri? .packedAdapter bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec protobuf_uuri_codec_packed_adapter_spec
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufUUriCodec::descriptor` -/
theorem protobuf_uuri_codec_descriptor_refines (c : codec.ProtobufUUriCodec) :
    ∃ d, codec.ProtobufUUriCodec.impl.descriptor c = ok d ∧
      (d = c.descriptor ∧ ∀ bs : Bytes, Protobuf.uri? (absDesc d) bs = Protobuf.uri? (absDesc c.descriptor) bs) := by
  obtain ⟨d, h, hd⟩ := ok_of_spec (protobuf_uuri_codec_descriptor_spec c)
  exact ⟨d, h, hd, fun _ => by rw [hd]⟩

/-- `codec::ProtobufUUriCodec::eq` -/
theorem protobuf_uuri_codec_eq_refines (a b : codec.ProtobufUUriCodec) :
    ∃ r, codec.ProtobufUUriCodec.Insts.CoreCmpPartialEqProtobufUUriCodec.eq a b = ok r ∧
      r = decide (absDesc a.descriptor = absDesc b.descriptor) :=
  ok_of_spec (protobuf_uuri_codec_eq_spec a b)

/-- `codec::ProtobufUUriCodec::wire_format` -/
theorem protobuf_uuri_codec_wire_format_refines (c : codec.ProtobufUUriCodec) :
    ∃ id, codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  ok_of_spec (protobuf_uuri_codec_wire_format_spec c)

/-- `codec::ProtobufUUriCodec::encode` -/
theorem protobuf_uuri_codec_encode_refines (c : codec.ProtobufUUriCodec)
    (msg : up_core.uri.UUri) (s : UUri) (h : UUriRel msg s) (out : Slice U8) :
    ∃ r, codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.encode c msg out = ok r ∧
      (match absDesc c.descriptor with
       | .current =>
         match r with
         | (.Ok n, out') =>
             n.val = (Protobuf.uri s).length ∧ (Protobuf.uri s).length ≤ out.length ∧
             out'.length = out.length ∧ Splice out out' 0 (Protobuf.uri s)
         | (.Err e, out') =>
             absCode e = 8 ∧ out' = out ∧ out.length < (Protobuf.uri s).length
       | .packedAdapter =>
         ∃ e, r = (.Err e, out) ∧ absCode e = 12) :=
  ok_of_spec (protobuf_uuri_codec_encode_spec c msg s h out)

/-- `codec::ProtobufUUriCodec::decode_into` -/
theorem protobuf_uuri_codec_decode_into_refines (c : codec.ProtobufUUriCodec)
    (bytes : Slice U8) (out : up_core.uri.UUri) :
    ∃ r, codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.decode_into c bytes out = ok r ∧
      (match r with
       | (.Ok _, decoded) =>
           ∃ s, uriGD (absDesc c.descriptor) (absBytes bytes) = .ok s ∧
             Protobuf.uri? (absDesc c.descriptor) (absBytes bytes) = some s ∧
             UUriRel decoded s
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (∀ s, uriGD (absDesc c.descriptor) (absBytes bytes) = .ok s →
             128 < s.authorityName.toUTF8.toList.length)) :=
  ok_of_spec (protobuf_uuri_codec_decode_into_spec c bytes out)

/-! ## `up-core::attributes` + `platform` + `transport` items -/

/-- `up_core::platform::usize_to_u32` -/
theorem usize_to_u32_refines (n : Usize) :
    ∃ o, up_core.platform.usize_to_u32 n = ok o ∧
      (o.map (·.val) = (if n.val ≤ 4294967295 then some n.val else none) ∧
       ∀ x ∈ o, varint 10 x.val = varint 5 n.val) := by
  obtain ⟨o, h, ho⟩ := ok_of_spec (usize_to_u32_spec n)
  refine ⟨o, h, ho, fun x hx => ?_⟩
  simp only [Option.mem_def] at hx; subst hx
  split at ho
  · rename_i hle
    simp only [Option.map_some, Option.some.injEq] at ho
    rw [ho]; exact varint_ten_eq_five n.val (by omega)
  · simp at ho

/-- `up_core::attributes::kind::UMessageType::to_i32` -/
theorem umessagetype_to_i32_refines (k : up_core.attributes.kind.UMessageType) :
    ∃ r, up_core.attributes.kind.UMessageType.impl.to_i32 k = ok r ∧
      absI32 r = (UPProtocol.Basics.descriptor (absKind k)).1 :=
  ok_of_spec (umessagetype_to_i32_spec k)

/-- `up_core::attributes::kind::UMessageType::from_i32` -/
theorem umessagetype_from_i32_refines (raw : I32) :
    ∃ r, up_core.attributes.kind.UMessageType.impl.from_i32 raw = ok r ∧
      (match r with
       | .Ok ok_k => UPProtocol.Basics.kind? (absI32 raw) = some (absOptKind ok_k)
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? (absI32 raw) = none) :=
  ok_of_spec (umessagetype_from_i32_spec raw)

/-- `up_core::status::RefusalCode::INVALID_ARGUMENT` -/
theorem refusal_code_invalid_argument_refines :
    ∃ c, up_core.status.RefusalCode.impl.INVALID_ARGUMENT = c ∧
      (c.refused_code = .InvalidArgument ∧
       (({ code := Int32.ofInt (ucodeNum c.refused_code) } : UStatus).code = 3)) :=
  ⟨_, rfl, refusal_code_invalid_argument_spec, by rw [refusal_code_invalid_argument_spec]; decide⟩

/-- `up_core::status::RefusalCode::RESOURCE_EXHAUSTED` -/
theorem refusal_code_resource_exhausted_refines :
    ∃ c, up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED = c ∧
      (c.refused_code = .ResourceExhausted ∧
       (({ code := Int32.ofInt (ucodeNum c.refused_code) } : UStatus).code = 8)) :=
  ⟨_, rfl, refusal_code_resource_exhausted_spec, by rw [refusal_code_resource_exhausted_spec]; decide⟩

/-- `up_core::status::RefusalCode::to_status_code` -/
theorem refusal_code_to_status_code_refines (c : up_core.status.RefusalCode) :
    ∃ s, up_core.status.RefusalCode.impl.to_status_code c = ok s ∧
      (s.raw.val = ucodeNum c.refused_code ∧
       (({ code := absCode s } : UStatus).code).toInt = ucodeNum c.refused_code) := by
  obtain ⟨s, h, hs⟩ := ok_of_spec (refusal_code_to_status_code_spec c)
  refine ⟨s, h, hs, ?_⟩
  have := Int32.toInt_ofInt_of_le (n := s.raw.val) (by scalar_tac) (by scalar_tac)
  simpa [absCode, hs] using this

/-- `up_core::attributes::UAttributesError::refusal_code` -/
theorem uattributes_error_refusal_code_refines (e : up_core.attributes.UAttributesError) :
    ∃ r, up_core.attributes.UAttributesError.impl.refusal_code e = ok r ∧
      (ucodeNum r.refused_code = (({ code := attrsErrorStatusRaw e } : UStatus).code).toInt ∧
       (r.refused_code = .InvalidArgument ∨ r.refused_code = .ResourceExhausted)) :=
  ok_of_spec (uattributes_error_refusal_code_spec e)

/-- `up_core::attributes::UAttributesError::to_status_code` -/
theorem uattributes_error_to_status_code_refines (e : up_core.attributes.UAttributesError) :
    ∃ c, up_core.attributes.UAttributesError.impl.to_status_code e = ok c ∧
      (({ code := absCode c } : UStatus).code = attrsErrorStatusRaw e) :=
  ok_of_spec (uattributes_error_to_status_code_spec e)

/-- `up_core::transport::copy_into` -/
theorem transport_copy_into_refines (dst : Slice U8) (offset : Usize) (src : Slice U8) :
    ∃ r, up_core.transport.copy_into dst offset src = ok r ∧
      (if offset.val + src.val.length ≤ dst.val.length then
        r.1 = true ∧
        (absBytes r.2 : Bytes) =
          (absBytes dst).take offset.val ++ absBytes src ++
            (absBytes dst).drop (offset.val + src.val.length)
      else r.1 = false ∧ r.2 = dst) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (transport_copy_into_spec dst offset src)
  refine ⟨r, h, ?_⟩
  split at hr
  · rename_i hle
    simp only [hle, ↓reduceIte]
    exact ⟨hr.1, by simp [absBytes, hr.2, List.map_append, List.map_take, List.map_drop]⟩
  · rename_i hle; simp only [hle, ↓reduceIte]; exact hr

/-- `up_core::uri::authority::AuthorityName::copy_from` -/
theorem authority_copy_from_refines (self src : up_core.uri.AuthorityName) :
    ∃ r, up_core.uri.authority.AuthorityName.impl.copy_from self src = ok r ∧
      (r = src ∧ ∀ (e : up_core.uri.EntityId) (m : U8) (rid : U16) (s : UUri),
        UUriRel { authority_field := src, entity_field := e, major_field := m, resource_field := rid } s →
        UUriRel { authority_field := r, entity_field := e, major_field := m, resource_field := rid } s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (authority_copy_from_spec self src)
  exact ⟨r, h, hr, fun _ _ _ _ hs => by rwa [hr]⟩

/-- `up_core::uri::UUri::copy_from` -/
theorem uuri_copy_from_refines (self src : up_core.uri.UUri) (s : UUri) (hs : UUriRel src s) :
    ∃ r, up_core.uri.UUri.impl.copy_from self src = ok r ∧ (r = src ∧ UUriRel r s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (uuri_copy_from_spec self src)
  exact ⟨r, h, hr, hr ▸ hs⟩

/-- `up_core::attributes::owned::copy_uuri_into` -/
theorem copy_uuri_into_refines (dst address : Option up_core.uri.UUri) (s : Option UUri)
    (hs : match address, s with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) :
    ∃ r, up_core.attributes.owned.copy_uuri_into dst address = ok r ∧
      (r = address ∧ (r = none ↔ s = none) ∧
       ∀ ru su, r = some ru → s = some su → UUriRel ru su) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (copy_uuri_into_spec dst address)
  subst hr
  refine ⟨r, h, rfl, ?_, fun ru su h1 h2 => ?_⟩
  · cases r <;> cases s <;> simp_all
  · subst h1; subst h2; exact hs

/-- `up_core::attributes::text::MAX_TEXT_LEN` -/
theorem max_text_len_refines :
    ∃ m, up_core.attributes.text.MAX_TEXT_LEN = m ∧
      (m.val = 4294967295 ∧ ∀ (k : UInt8) (bs : Bytes), bs.length ≤ m.val →
        bs.length < 2 ^ 31 → (Protobuf.block k bs).length = 1 + (varint 5 bs.length).length + bs.length) :=
  ⟨_, rfl, max_text_len_val, fun k bs _ _ => by simp [Protobuf.block, List.length_append, List.length_cons]; omega⟩

/-- `up_core::attributes::text::BoundedText::ZERO` -/
theorem bounded_zero_refines (N : Usize) :
    ∃ t, up_core.attributes.text.BoundedText.impl.ZERO N = t ∧
      (t.length.val = 0 ∧ storedText t = [] ∧ Protobuf.string? (storedText t) = some "") :=
  ⟨_, rfl, (bounded_zero_spec N).1, (bounded_zero_spec N).2, by rw [(bounded_zero_spec N).2]; decide⟩

/-- `up_core::attributes::text::BoundedText::as_bytes` -/
theorem bounded_as_bytes_refines {N : Usize} (t : up_core.attributes.text.BoundedText N) :
    ∃ r, up_core.attributes.text.BoundedText.impl.as_bytes t = ok r ∧
      (absBytes r = storedText t ∧ Protobuf.string? (absBytes r) = Protobuf.string? (storedText t) ∧
       (t.length.val ≤ N.val → r.length = t.length.val)) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (bounded_as_bytes_spec t)
  exact ⟨r, h, h1, by rw [h1], h2⟩

/-- `up_core::attributes::text::BoundedText::clear` -/
theorem bounded_clear_refines {N : Usize} (t : up_core.attributes.text.BoundedText N) :
    ∃ r, up_core.attributes.text.BoundedText.impl.clear t = ok r ∧
      (r.length.val = 0 ∧ storedText r = [] ∧ Protobuf.string? (storedText r) = some "" ∧
       r.bytes = Array.repeat N 0#u8) := by
  obtain ⟨r, h, h1, h2, h3⟩ := ok_of_spec (bounded_clear_spec t)
  exact ⟨r, h, h1, h2, by rw [h2]; decide, h3⟩

/-- `up_core::attributes::text::BoundedText::copy_from_bytes` -/
theorem bounded_copy_from_bytes_refines {N : Usize} (t : up_core.attributes.text.BoundedText N)
    (text : Slice U8) :
    ∃ r, up_core.attributes.text.BoundedText.impl.copy_from_bytes t text = ok r ∧
      (if TextFits N text then
        r.length.val = text.length ∧ r.length.val ≤ N.val ∧ storedText r = absBytes text ∧
        Protobuf.string? (storedText r) = Protobuf.string? (absBytes text)
      else r = t) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (bounded_copy_from_bytes_spec t text)
  refine ⟨r, h, ?_⟩
  by_cases hf : TextFits N text
  · rw [ite_eq_left hf] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2, by rw [hr.2.2]⟩
  · rw [ite_eq_right hf] at hr ⊢; exact hr

/-- `up_core::attributes::text::TokenSlot::EMPTY` -/
theorem token_slot_empty_refines (N : Usize) :
    ∃ slot, up_core.attributes.text.TokenSlot.impl.EMPTY N = slot ∧
      (slot.present = false ∧ slot.text.length.val = 0 ∧
       (if slot.present then some (storedText slot.text) else none) =
         (({} : Protobuf.DecodedAttributes).token.map (fun s => s.toUTF8.toList))) :=
  ⟨_, rfl, (token_slot_empty_spec N).1, (token_slot_empty_spec N).2,
    by rw [(token_slot_empty_spec N).1]; rfl⟩

/-- `up_core::attributes::text::TokenSlot::as_bytes` -/
theorem token_slot_as_bytes_refines {N : Usize} (slot : up_core.attributes.text.TokenSlot N) :
    ∃ o, up_core.attributes.text.TokenSlot.impl.as_bytes slot = ok o ∧
      (o.map absBytes = (if slot.present then some (storedText slot.text) else none) ∧
       o.bind (fun bs => Protobuf.string? (absBytes bs)) =
         if slot.present then Protobuf.string? (storedText slot.text) else none) := by
  obtain ⟨o, h, ho⟩ := ok_of_spec (token_slot_as_bytes_spec slot)
  refine ⟨o, h, ho, ?_⟩
  cases hpres : slot.present <;> cases o <;> simp_all

/-- `up_core::attributes::text::TokenSlot::put_into` -/
theorem token_slot_put_into_refines {N : Usize} (slot : up_core.attributes.text.TokenSlot N)
    (bytes : Option (Slice U8)) (hfit : ∀ s, bytes = some s → TextFits N s) :
    ∃ r, up_core.attributes.text.TokenSlot.impl.put_into slot bytes = ok r ∧
      ((if r.present then some (storedText r.text) else none) = bytes.map absBytes ∧
       (r.present = true → r.text.length.val ≤ N.val) ∧
       ∀ t : Option String, bytes.map absBytes = t.map (fun s => s.toUTF8.toList) →
         (if r.present then some (storedText r.text) else none) =
           (({ token := t } : Protobuf.DecodedAttributes).token.map (fun s => s.toUTF8.toList))) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (token_slot_put_into_spec slot bytes hfit)
  exact ⟨r, h, h1, h2, fun t ht => by rw [h1, ht]⟩

/-- `up_core::attributes::trace::TraceParent::as_bytes` -/
theorem traceparent_as_bytes_refines {N : Usize} (tp : up_core.attributes.trace.TraceParent N) :
    ∃ r, up_core.attributes.trace.TraceParent.impl.as_bytes tp = ok r ∧
      (absBytes r = storedText tp.text ∧ Protobuf.string? (absBytes r) = Protobuf.string? (storedText tp.text) ∧
       (tp.text.length.val ≤ N.val → r.length = tp.text.length.val)) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (traceparent_as_bytes_spec tp)
  exact ⟨r, h, h1, by rw [h1], h2⟩

/-- `up_core::attributes::trace::TraceParent::put_into` -/
theorem traceparent_put_into_refines {N : Usize}
    (dst : Option (up_core.attributes.trace.TraceParent N))
    (bytes : Option (Slice U8)) (hfit : ∀ s, bytes = some s → TextFits N s) :
    ∃ r, up_core.attributes.trace.TraceParent.impl.put_into dst bytes = ok r ∧
      (r.map (fun tp => storedText tp.text) = bytes.map absBytes ∧
       (∀ tp, r = some tp → tp.text.length.val ≤ N.val) ∧
       ∀ t : Option String, bytes.map absBytes = t.map (fun s => s.toUTF8.toList) →
         r.map (fun tp => storedText tp.text) =
           (({ traceparent := t } : Protobuf.DecodedAttributes).traceparent.map (fun s => s.toUTF8.toList))) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (traceparent_put_into_spec dst bytes hfit)
  exact ⟨r, h, h1, h2, fun t ht => by rw [h1, ht]⟩

/-- `up_core::attributes::header::UAttributesRef::empty` -/
theorem uattributes_ref_empty_refines :
    ∃ r, up_core.attributes.header.UAttributesRef.impl.empty = ok r ∧
      UAttributesRefRel r ({} : Protobuf.DecodedAttributes) :=
  ok_of_spec uattributes_ref_empty_spec

/-- `up_core::attributes::owned::text_too_long` -/
theorem text_too_long_refines (bytes : Option (Slice U8)) (limit : Usize) :
    ∃ b, up_core.attributes.owned.text_too_long bytes limit = ok b ∧
      (b = decide (∃ s, bytes = some s ∧ ¬ TextFits limit s) ∧
       ∀ s : String, bytes.map absBytes = some s.toUTF8.toList →
         b = decide (¬ (s.toUTF8.toList.length ≤ limit.val ∧ s.toUTF8.toList.length ≤ 4294967295)) ∧
         b = !ownedCapsFit limit limit { token := some s }) := by
  obtain ⟨b, h, hb⟩ := ok_of_spec (text_too_long_spec bytes limit)
  refine ⟨b, h, hb, fun s hs => ?_⟩
  cases bytes with
  | none => simp at hs
  | some sl =>
    simp only [Option.map_some, Option.some.injEq] at hs
    have hlen : s.toUTF8.toList.length = sl.length := by rw [← hs, absBytes_length]
    refine ⟨?_, ?_⟩
    · rw [hb, hlen]; simp [TextFits]
    · rw [hb]; unfold ownedCapsFit
      simp only [Option.all_some, Option.all_none, Bool.and_true]
      rw [hlen]
      by_cases hp : TextFits limit sl
      · simp [hp, TextFits]
      · simp [hp]; simp only [TextFits, Slice.length] at hp; omega

/-- `up_core::attributes::owned::UAttributes::empty_raw` -/
theorem uattributes_empty_raw_refines (T R : Usize) :
    ∃ o, up_core.attributes.owned.UAttributes.impl.empty_raw T R = ok o ∧
      OwnedAttributesRel o ({} : Protobuf.DecodedAttributes) :=
  ok_of_spec (uattributes_empty_raw_spec T R)

/-- `up_core::attributes::owned::UAttributes::EMPTY` -/
theorem uattributes_empty_refines (T R : Usize) :
    ∃ o, up_core.attributes.owned.UAttributes.impl.EMPTY T R = ok o ∧
      OwnedAttributesRel o ({} : Protobuf.DecodedAttributes) :=
  ok_of_spec (uattributes_empty_spec T R)

/-- `up_core::attributes::owned::UAttributes::fits_ref` -/
theorem uattributes_fits_ref_refines (T R : Usize) (view : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (hrel : UAttributesRefRel view a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.fits_ref T R view = ok r ∧
      (match r with
       | .Ok _ => ownedCapsFit T R a = true ∧
           (∀ s, view.token = some s → TextFits T s) ∧
           (∀ s, view.traceparent = some s → TextFits R s)
       | .Err .TokenTooLong => ownedCapsFit T R a = false ∧
           ∃ s, view.token = some s ∧ ¬ TextFits T s
       | .Err .TraceParentTooLong => ownedCapsFit T R a = false ∧
           (∀ s, view.token = some s → TextFits T s) ∧
           ∃ s, view.traceparent = some s ∧ ¬ TextFits R s
       | .Err _ => False) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (uattributes_fits_ref_spec T R view)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok _ =>
    refine ⟨?_, hr.1, hr.2⟩
    unfold ownedCapsFit
    have h1 : a.token.all (fun s => decide (s.toUTF8.toList.length ≤ T.val ∧ s.toUTF8.toList.length ≤ 4294967295)) = true := by
      have ht := hrel.token
      cases hat : a.token with
      | none => rfl
      | some s =>
        cases hvt : view.token with
        | none => rw [hat, hvt] at ht; simp at ht
        | some bs =>
          rw [hat, hvt] at ht; simp only [Option.map_some, Option.some.injEq] at ht
          have hlen : s.toUTF8.toList.length = bs.length := by rw [← ht, absBytes_length]
          simp only [Option.all_some, decide_eq_true_eq, hlen]
          exact hr.1 bs hvt
    have h2 : a.traceparent.all (fun s => decide (s.toUTF8.toList.length ≤ R.val ∧ s.toUTF8.toList.length ≤ 4294967295)) = true := by
      have ht := hrel.traceparent
      cases hat : a.traceparent with
      | none => rfl
      | some s =>
        cases hvt : view.traceparent with
        | none => rw [hat, hvt] at ht; simp at ht
        | some bs =>
          rw [hat, hvt] at ht; simp only [Option.map_some, Option.some.injEq] at ht
          have hlen : s.toUTF8.toList.length = bs.length := by rw [← ht, absBytes_length]
          simp only [Option.all_some, decide_eq_true_eq, hlen]
          exact hr.2 bs hvt
    rw [h1, h2]; rfl
  | Err e =>
    cases e with
    | TokenTooLong =>
      obtain ⟨bs, hbs, hnf⟩ := hr
      refine ⟨?_, bs, hbs, hnf⟩
      unfold ownedCapsFit
      have ht := hrel.token
      cases hat : a.token with
      | none => rw [hat, hbs] at ht; simp at ht
      | some s =>
        rw [hat, hbs] at ht; simp only [Option.map_some, Option.some.injEq] at ht
        have hlen : s.toUTF8.toList.length = bs.length := by rw [← ht, absBytes_length]
        have hf : decide (s.toUTF8.toList.length ≤ T.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
          rw [decide_eq_false_iff_not, hlen]; exact hnf
        simp only [Option.all_some, hf, Bool.false_and]
    | TraceParentTooLong =>
      obtain ⟨htok, bs, hbs, hnf⟩ := hr
      refine ⟨?_, htok, bs, hbs, hnf⟩
      unfold ownedCapsFit
      have ht := hrel.traceparent
      cases hat : a.traceparent with
      | none => rw [hat, hbs] at ht; simp at ht
      | some s =>
        rw [hat, hbs] at ht; simp only [Option.map_some, Option.some.injEq] at ht
        have hlen : s.toUTF8.toList.length = bs.length := by rw [← ht, absBytes_length]
        have hf : decide (s.toUTF8.toList.length ≤ R.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
          rw [decide_eq_false_iff_not, hlen]; exact hnf
        simp only [Option.all_some, hf, Bool.and_false]
    | UnknownMessageType => exact hr
    | UnknownPriority => exact hr
    | EncodingTooWide => exact hr

/-- `up_core::attributes::owned::UAttributes::copy_fields_from_ref` -/
theorem uattributes_copy_fields_from_ref_refines {T R : Usize}
    (self : up_core.attributes.owned.UAttributes T R)
    (view : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (hrel : UAttributesRefRel view a)
    (htok : ∀ s, view.token = some s → TextFits T s)
    (htr : ∀ s, view.traceparent = some s → TextFits R s) :
    ∃ o, up_core.attributes.owned.UAttributes.impl.copy_fields_from_ref self view = ok o ∧
      OwnedAttributesRel o a :=
  ok_of_spec (uattributes_copy_fields_from_ref_spec self view a hrel htok htr)

/-- `up_core::attributes::owned::UAttributes::copy_from_raw_ref` -/
theorem uattributes_copy_from_raw_ref_refines {T R : Usize}
    (self : up_core.attributes.owned.UAttributes T R)
    (view : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (hrel : UAttributesRefRel view a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref self view = ok r ∧
      (match r with
       | (.Ok _, out') => OwnedAttributesRel out' a
       | (.Err e, out') => out' = self ∧
           ((e = .TokenTooLong ∧ ∃ s, view.token = some s ∧ ¬ TextFits T s) ∨
            (e = .TraceParentTooLong ∧ ∃ s, view.traceparent = some s ∧ ¬ TextFits R s))) :=
  ok_of_spec (uattributes_copy_from_raw_ref_spec self view a hrel)

/-- `up_core::attributes::owned::UAttributes::source` -/
theorem uattributes_source_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.source o = ok r ∧
      (r = o.source ∧ match r, a.source with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) := by
  obtain ⟨r, heq, hr⟩ := ok_of_spec (uattributes_source_spec o)
  exact ⟨r, heq, hr, hr ▸ h.source⟩

/-- `up_core::attributes::owned::UAttributes::sink` -/
theorem uattributes_sink_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.sink o = ok r ∧
      (r = o.sink ∧ match r, a.sink with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) := by
  obtain ⟨r, heq, hr⟩ := ok_of_spec (uattributes_sink_spec o)
  exact ⟨r, heq, hr, hr ▸ h.sink⟩

/-- `up_core::attributes::owned::UAttributes::expose_token` -/
theorem uattributes_expose_token_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.expose_token o = ok r ∧
      r.map absBytes = a.token.map (fun s => s.toUTF8.toList) := by
  obtain ⟨r, heq, hr⟩ := ok_of_spec (uattributes_expose_token_spec o)
  exact ⟨r, heq, hr.trans h.token⟩

/-- `up_core::attributes::owned::UAttributes::token` -/
theorem uattributes_token_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.token o = ok r ∧
      r.map absBytes = a.token.map (fun s => s.toUTF8.toList) := by
  obtain ⟨r, heq, hr⟩ := ok_of_spec (uattributes_token_spec o)
  exact ⟨r, heq, hr.trans h.token⟩

/-- `up_core::attributes::owned::UAttributes::traceparent` -/
theorem uattributes_traceparent_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ r, up_core.attributes.owned.UAttributes.impl.traceparent o = ok r ∧
      r.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList) := by
  obtain ⟨r, heq, hr⟩ := ok_of_spec (uattributes_traceparent_spec o)
  exact ⟨r, heq, hr.trans h.traceparent⟩

/-- `up_core::attributes::owned::UAttributes::as_attributes_ref` -/
theorem uattributes_as_attributes_ref_refines {T R : Usize}
    (o : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel o a) :
    ∃ view, up_core.attributes.owned.UAttributes.impl.as_attributes_ref o = ok view ∧
      UAttributesRefRel view a :=
  ok_of_spec (uattributes_as_attributes_ref_spec o a h)

/-! ## New helpers in `message.rs`, `uuid.rs`, `uri.rs` -/

/-- `message::block_len_for` -/
theorem block_len_for_refines (body_len : Usize) :
    ∃ o, message.block_len_for body_len = ok o ∧
      (match o with
       | none => 2 ^ 31 ≤ body_len.val
       | some n => body_len.val < 2 ^ 31 ∧
           n.val = 1 + (varint 5 body_len.val).length + body_len.val ∧
           ∀ (key : UInt8) (bs : Bytes), bs.length = body_len.val →
             n.val = (Protobuf.block key bs).length) :=
  ok_of_spec (block_len_for_spec body_len)

/-- `uuid::read_uuid_into` -/
theorem read_uuid_into_refines (bs : Slice U8) (init_msb init_lsb : U64) :
    ∃ r, uuid.read_uuid_into bs init_msb init_lsb = ok r ∧
      (r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
       (match r, readWordsGD bs.length (wordsUuid init_msb init_lsb) (absBytes bs) with
        | .Ok u, .ok su => absUuid u = su
        | .Err e, .error e' => absErr e = e'
        | _, _ => False) ∧
       Agrees (readWordsGD bs.length (wordsUuid init_msb init_lsb) (absBytes bs))
         (Protobuf.readWords bs.length (wordsUuid init_msb init_lsb) (absBytes bs))) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := ok_of_spec (read_uuid_into_spec bs init_msb init_lsb)
  exact ⟨r, h, h1, h2, h3, h4, readWordsGD_agrees bs.length (wordsUuid init_msb init_lsb) (absBytes bs)⟩

/-- `uri::write_uuri_at` -/
theorem write_uuri_at_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s)
    (out : Slice U8) (initial : Usize) (hinit : initial.val ≤ out.length) :
    ∃ r, uri.write_uuri_at u out initial = ok r ∧ Emit true out initial.val (Protobuf.uri s) r :=
  ok_of_spec (write_uuri_at_spec u s h out initial hinit)

/-- `uri::merge_uri_fields` -/
theorem merge_uri_fields_refines (d : Protobuf.Descriptor) (outer sub : Slice U8)
    (acc : Option uri.UriFields) (frag : uri.UriFields) (base_offset : Usize)
    (sacc : Option Protobuf.Fields) (sfrag : Protobuf.Fields)
    (hacc : match acc, sacc with | none, none => True | some r, some f => UriFieldsRel d outer r f | _, _ => False)
    (hfrag : UriFieldsRel d sub frag sfrag)
    (hbase : base_offset.val + sub.length ≤ outer.length)
    (hsub : absBytes sub = absRange outer base_offset.val (base_offset.val + sub.length)) :
    ∃ r, uri.merge_uri_fields acc frag base_offset = ok r ∧
      UriFieldsRel d outer r (mergeFields (sacc.getD {}) sfrag) :=
  ok_of_spec (merge_uri_fields_spec d outer sub acc frag base_offset sacc sfrag hacc hfrag hbase hsub)

/-! ## `attributes.rs` (`UAttributes` / `UMessage` protobuf codec) -/

/-- `attributes::ATTR_ID_KEY` -/
theorem attr_id_key_refines :
    ∃ k, attributes.ATTR_ID_KEY = k ∧
      ∀ id : UUID, (Protobuf.uattributes { id := some id }).head? = some (toByte k) :=
  ⟨_, rfl, fun id => by simp [attr_id_key_eq, toByte, Protobuf.uattributes, Protobuf.block]⟩

/-- `attributes::ATTR_TYPE_KEY` -/
theorem attr_type_key_refines :
    ∃ k, attributes.ATTR_TYPE_KEY = k ∧
      ∀ c : Int32, c ≠ 0 → (Protobuf.uattributes { kind := c }).head? = some (toByte k) :=
  ⟨_, rfl, fun c hc => by simp [attr_type_key_eq, toByte, Protobuf.uattributes, hc]⟩

/-- `attributes::ATTR_SOURCE_KEY` -/
theorem attr_source_key_refines :
    ∃ k, attributes.ATTR_SOURCE_KEY = k ∧
      ∀ u : UUri, (Protobuf.uattributes { source := some u }).head? = some (toByte k) :=
  ⟨_, rfl, fun u => by simp [attr_source_key_eq, toByte, Protobuf.uattributes, Protobuf.block]⟩

/-- `attributes::ATTR_SINK_KEY` -/
theorem attr_sink_key_refines :
    ∃ k, attributes.ATTR_SINK_KEY = k ∧
      ∀ u : UUri, (Protobuf.uattributes { sink := some u }).head? = some (toByte k) :=
  ⟨_, rfl, fun u => by simp [attr_sink_key_eq, toByte, Protobuf.uattributes, Protobuf.block]⟩

/-- `attributes::ATTR_PRIORITY_KEY` -/
theorem attr_priority_key_refines :
    ∃ k, attributes.ATTR_PRIORITY_KEY = k ∧
      ∀ p : Int32, p ≠ 0 → (Protobuf.uattributes { priority := p }).head? = some (toByte k) :=
  ⟨_, rfl, fun p hp => by simp [attr_priority_key_eq, toByte, Protobuf.uattributes, hp]⟩

/-- `attributes::ATTR_TTL_KEY` -/
theorem attr_ttl_key_refines :
    ∃ k, attributes.ATTR_TTL_KEY = k ∧
      ∀ ttl : Fin (2 ^ 32), ttl.val ≠ 0 → (Protobuf.uattributes { ttl := ttl }).head? = some (toByte k) :=
  ⟨_, rfl, fun ttl ht => by simp [attr_ttl_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar, ht]⟩

/-- `attributes::ATTR_PERMISSION_LEVEL_KEY` -/
theorem attr_permission_level_key_refines :
    ∃ k, attributes.ATTR_PERMISSION_LEVEL_KEY = k ∧
      ∀ pl : Fin (2 ^ 32), (Protobuf.uattributes { permissionLevel := some pl }).head? = some (toByte k) :=
  ⟨_, rfl, fun pl => by simp [attr_permission_level_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar]⟩

/-- `attributes::ATTR_COMMSTATUS_KEY` -/
theorem attr_commstatus_key_refines :
    ∃ k, attributes.ATTR_COMMSTATUS_KEY = k ∧
      ∀ cs : Int32, (Protobuf.uattributes { commstatus := some cs }).head? = some (toByte k) :=
  ⟨_, rfl, fun cs => by simp [attr_commstatus_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar]⟩

/-- `attributes::ATTR_REQID_KEY` -/
theorem attr_reqid_key_refines :
    ∃ k, attributes.ATTR_REQID_KEY = k ∧
      ∀ rid : UUID, (Protobuf.uattributes { requestId := some rid }).head? = some (toByte k) :=
  ⟨_, rfl, fun rid => by simp [attr_reqid_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar, Protobuf.block]⟩

/-- `attributes::ATTR_TOKEN_KEY` -/
theorem attr_token_key_refines :
    ∃ k, attributes.ATTR_TOKEN_KEY = k ∧
      ∀ tok : String, (Protobuf.uattributes { token := some tok }).head? = some (toByte k) :=
  ⟨_, rfl, fun tok => by simp [attr_token_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar, Protobuf.block]⟩

/-- `attributes::ATTR_TRACEPARENT_KEY` -/
theorem attr_traceparent_key_refines :
    ∃ k, attributes.ATTR_TRACEPARENT_KEY = k ∧
      ∀ tr : String, (Protobuf.uattributes { traceparent := some tr }).head? = some (toByte k) :=
  ⟨_, rfl, fun tr => by simp [attr_traceparent_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar, Protobuf.block]⟩

/-- `attributes::ATTR_ENCODING_KEY` -/
theorem attr_encoding_key_refines :
    ∃ k, attributes.ATTR_ENCODING_KEY = k ∧
      ∀ enc : Fin 65536, (Protobuf.uattributes { encoding := some enc }).head? = some (toByte k) :=
  ⟨_, rfl, fun enc => by simp [attr_encoding_key_eq, toByte, Protobuf.uattributes, Protobuf.scalar]⟩

/-- `attributes::MSG_ATTRIBUTES_KEY` -/
theorem msg_attributes_key_refines :
    ∃ k, attributes.MSG_ATTRIBUTES_KEY = k ∧
      ∀ (a : Protobuf.DecodedAttributes) (pay : Option Bytes),
        (Protobuf.uattributes a).isEmpty = false →
        (Protobuf.umessage { attributes := a, payload := pay }).head? = some (toByte k) :=
  ⟨_, rfl, fun a pay hne => by simp [msg_attributes_key_eq, toByte, Protobuf.umessage, Protobuf.block, hne]⟩

/-- `attributes::MSG_PAYLOAD_KEY` -/
theorem msg_payload_key_refines :
    ∃ k, attributes.MSG_PAYLOAD_KEY = k ∧
      ∀ pay : Bytes, (Protobuf.umessage { attributes := {}, payload := some pay }).head? = some (toByte k) :=
  ⟨_, rfl, fun pay => by
    have hemp : (Protobuf.uattributes {}).isEmpty = true := by decide
    simp [msg_payload_key_eq, toByte, Protobuf.umessage, Protobuf.block, hemp]⟩

/-- `attributes::ENCODING_LIMIT` -/
theorem encoding_limit_refines :
    ∃ lim, attributes.ENCODING_LIMIT = lim ∧
      (lim.val = 65536 ∧ ∀ (e : Fin 65536), e.val < lim.val ∧
        (Protobuf.uattributes { encoding := some e }).head? = some 96) :=
  ⟨_, rfl, encoding_limit_val, fun e => ⟨by rw [encoding_limit_val]; exact e.isLt,
    by simp [Protobuf.uattributes, Protobuf.scalar]⟩⟩

/-- `attributes::AttrFields::EMPTY` -/
theorem attr_fields_empty_refines (d : Protobuf.Descriptor) (outer : Slice U8) :
    ∃ f, attributes.AttrFields.impl.EMPTY = f ∧ AttrFieldsRel d outer f ({} : Protobuf.WireAttributes) :=
  ⟨_, rfl, attr_fields_empty_rel d outer⟩

/-- `attributes::DecodedAttributes::id` -/
theorem decoded_attributes_id_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.id d = ok o ∧ (o = d.id ∧ o.map absUuid = a.id) :=
  ok_of_spec (decoded_attributes_id_spec d a h)

/-- `attributes::DecodedAttributes::kind_raw` -/
theorem decoded_attributes_kind_raw_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ k, attributes.DecodedAttributes.impl.kind_raw d = ok k ∧ (k = d.kind_raw ∧ absI32 k = a.kind) :=
  ok_of_spec (decoded_attributes_kind_raw_spec d a h)

/-- `attributes::DecodedAttributes::kind` -/
theorem decoded_attributes_kind_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ r, attributes.DecodedAttributes.impl.kind d = ok r ∧
      (match r with
       | .Ok ok_k => UPProtocol.Basics.kind? a.kind = some (absOptKind ok_k)
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? a.kind = none) :=
  ok_of_spec (decoded_attributes_kind_spec d a h)

/-- `attributes::DecodedAttributes::source` -/
theorem decoded_attributes_source_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.source d = ok o ∧
      (o = d.source ∧ match o, a.source with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) := by
  obtain ⟨o, heq, ho⟩ := ok_of_spec (decoded_attributes_source_spec d)
  exact ⟨o, heq, ho, ho ▸ h.source⟩

/-- `attributes::DecodedAttributes::sink` -/
theorem decoded_attributes_sink_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.sink d = ok o ∧
      (o = d.sink ∧ match o, a.sink with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) := by
  obtain ⟨o, heq, ho⟩ := ok_of_spec (decoded_attributes_sink_spec d)
  exact ⟨o, heq, ho, ho ▸ h.sink⟩

/-- `attributes::DecodedAttributes::priority` -/
theorem decoded_attributes_priority_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ p, attributes.DecodedAttributes.impl.priority d = ok p ∧ (p = d.priority ∧ absI32 p = a.priority) :=
  ok_of_spec (decoded_attributes_priority_spec d a h)

/-- `attributes::DecodedAttributes::ttl` -/
theorem decoded_attributes_ttl_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ t, attributes.DecodedAttributes.impl.ttl d = ok t ∧ (t = d.ttl ∧ t.val = a.ttl.val) :=
  ok_of_spec (decoded_attributes_ttl_spec d a h)

/-- `attributes::DecodedAttributes::permission_level` -/
theorem decoded_attributes_permission_level_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ p, attributes.DecodedAttributes.impl.permission_level d = ok p ∧
      (p = d.permission_level ∧ p.map (·.val) = a.permissionLevel.map (·.val)) :=
  ok_of_spec (decoded_attributes_permission_level_spec d a h)

/-- `attributes::DecodedAttributes::commstatus` -/
theorem decoded_attributes_commstatus_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ c, attributes.DecodedAttributes.impl.commstatus d = ok c ∧
      (c = d.commstatus ∧ c.map absCode = a.commstatus) :=
  ok_of_spec (decoded_attributes_commstatus_spec d a h)

/-- `attributes::DecodedAttributes::request_id` -/
theorem decoded_attributes_request_id_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.request_id d = ok o ∧
      (o = d.request_id ∧ o.map absUuid = a.requestId) :=
  ok_of_spec (decoded_attributes_request_id_spec d a h)

/-- `attributes::DecodedAttributes::token_bytes` -/
theorem decoded_attributes_token_bytes_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.token_bytes d = ok o ∧
      (o = d.token ∧ o.map absBytes = a.token.map (fun s => s.toUTF8.toList)) :=
  ok_of_spec (decoded_attributes_token_bytes_spec d a h)

/-- `attributes::DecodedAttributes::token` -/
theorem decoded_attributes_token_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.token d = ok o ∧
      o.map absBytes = a.token.map (fun s => s.toUTF8.toList) :=
  ok_of_spec (decoded_attributes_token_spec d a h)

/-- `attributes::DecodedAttributes::traceparent_bytes` -/
theorem decoded_attributes_traceparent_bytes_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.traceparent_bytes d = ok o ∧
      (o = d.traceparent ∧ o.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList)) :=
  ok_of_spec (decoded_attributes_traceparent_bytes_spec d a h)

/-- `attributes::DecodedAttributes::traceparent` -/
theorem decoded_attributes_traceparent_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.traceparent d = ok o ∧
      o.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList) :=
  ok_of_spec (decoded_attributes_traceparent_spec d a h)

/-- `attributes::DecodedAttributes::encoding` -/
theorem decoded_attributes_encoding_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ o, attributes.DecodedAttributes.impl.encoding d = ok o ∧
      (o = d.encoding ∧ o.map (·.val) = a.encoding.map (·.val)) :=
  ok_of_spec (decoded_attributes_encoding_spec d a h)

/-- `attributes::DecodedAttributes::as_attributes_ref` -/
theorem decoded_attributes_as_attributes_ref_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ r, attributes.DecodedAttributes.impl.as_attributes_ref d = ok r ∧
      (match r with
       | .Ok view => UAttributesRefRel view a ∧ UPProtocol.Basics.kind? a.kind = some (absOptKind view.kind)
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? a.kind = none) :=
  ok_of_spec (decoded_attributes_as_attributes_ref_spec d a h)

/-- `attributes::opt_uuid_eq` -/
theorem opt_uuid_eq_refines (a b : Option up_core.uuid.UUID) :
    ∃ r, attributes.opt_uuid_eq a b = ok r ∧ r = decide (a.map absUuid = b.map absUuid) :=
  ok_of_spec (opt_uuid_eq_spec a b)

/-- `attributes::uuri_eq` -/
theorem uuri_eq_refines (u1 u2 : up_core.uri.UUri) (s1 s2 : UUri)
    (h1 : UUriRel u1 s1) (h2 : UUriRel u2 s2) :
    ∃ b, attributes.uuri_eq u1 u2 = ok b ∧ b = decide (s1 = s2) :=
  ok_of_spec (uuri_eq_spec u1 u2 s1 s2 h1 h2)

/-- `attributes::opt_uuri_eq` -/
theorem opt_uuri_eq_refines (o1 o2 : Option up_core.uri.UUri) (s1 s2 : Option UUri)
    (h1 : match o1, s1 with | none, none => True | some u, some s => UUriRel u s | _, _ => False)
    (h2 : match o2, s2 with | none, none => True | some u, some s => UUriRel u s | _, _ => False) :
    ∃ b, attributes.opt_uuri_eq o1 o2 = ok b ∧ b = decide (s1 = s2) :=
  ok_of_spec (opt_uuri_eq_spec o1 o2 s1 s2 h1 h2)

/-- `attributes::opt_u32_eq` -/
theorem opt_u32_eq_refines (a b : Option U32) (sa sb : Option (Fin (2 ^ 32)))
    (ha : a.map (·.val) = sa.map (·.val)) (hb : b.map (·.val) = sb.map (·.val)) :
    ∃ r, attributes.opt_u32_eq a b = ok r ∧
      r = decide (({ permissionLevel := sa } : Protobuf.DecodedAttributes) =
        { permissionLevel := sb }) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (opt_u32_eq_spec a b)
  refine ⟨r, h, ?_⟩
  rw [hr, ha, hb]
  simp only [decide_eq_decide, Protobuf.DecodedAttributes.mk.injEq, true_and, and_true]
  cases sa <;> cases sb <;> simp [Fin.ext_iff]

/-- `attributes::opt_status_code_eq` -/
theorem opt_status_code_eq_refines (a b : Option up_core.status.UStatusCode) :
    ∃ r, attributes.opt_status_code_eq a b = ok r ∧
      r = decide (({ commstatus := a.map absCode } : Protobuf.DecodedAttributes) =
        { commstatus := b.map absCode }) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (opt_status_code_eq_spec a b)
  exact ⟨r, h, by rw [hr]; simp [Protobuf.DecodedAttributes.mk.injEq]⟩

/-- `attributes::opt_encoding_eq` -/
theorem opt_encoding_eq_refines (a b : Option up_core.attributes.encoding.EncodingId)
    (sa sb : Option (Fin 65536))
    (ha : a.map (·.val) = sa.map (·.val)) (hb : b.map (·.val) = sb.map (·.val)) :
    ∃ r, attributes.opt_encoding_eq a b = ok r ∧
      r = decide (({ encoding := sa } : Protobuf.DecodedAttributes) =
        { encoding := sb }) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (opt_encoding_eq_spec a b)
  refine ⟨r, h, ?_⟩
  rw [hr, ha, hb]
  simp only [decide_eq_decide, Protobuf.DecodedAttributes.mk.injEq, true_and]
  cases sa <;> cases sb <;> simp [Fin.ext_iff]

/-- `attributes::opt_kind_eq` -/
theorem opt_kind_eq_refines (a b : Option up_core.attributes.kind.UMessageType) :
    ∃ r, attributes.opt_kind_eq a b = ok r ∧
      r = decide ((UPProtocol.Basics.descriptor (absOptKind a)).1 =
        (UPProtocol.Basics.descriptor (absOptKind b)).1) :=
  ok_of_spec (opt_kind_eq_spec a b)

/-- `attributes::attributes_ref_eq` -/
theorem attributes_ref_eq_refines (r1 r2 : up_core.attributes.header.UAttributesRef)
    (a1 a2 : Protobuf.DecodedAttributes)
    (h1 : UAttributesRefRel r1 a1) (h2 : UAttributesRefRel r2 a2) :
    ∃ b, attributes.attributes_ref_eq r1 r2 = ok b ∧ b = decide (a1 = a2) :=
  ok_of_spec (attributes_ref_eq_spec r1 r2 a1 a2 h1 h2)

/-- `attributes::DecodedAttributes::eq` -/
theorem decoded_attributes_eq_refines (d1 d2 : attributes.DecodedAttributes)
    (a1 a2 : Protobuf.DecodedAttributes)
    (h1 : DecodedAttributesRel d1 a1) (h2 : DecodedAttributesRel d2 a2) :
    ∃ b, attributes.DecodedAttributes.Insts.CoreCmpPartialEqDecodedAttributes.eq d1 d2 = ok b ∧
      b = decide (a1 = a2) :=
  ok_of_spec (decoded_attributes_eq_spec d1 d2 a1 a2 h1 h2)

/-- `attributes::DecodedMessage::attributes` -/
theorem decoded_message_attributes_refines (m : attributes.DecodedMessage)
    (w : Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    ∃ a, attributes.DecodedMessage.impl.attributes m = ok a ∧
      (a = m.attributes ∧ DecodedAttributesRel a w.attributes) := by
  obtain ⟨a, heq, ha⟩ := ok_of_spec (decoded_message_attributes_spec m)
  exact ⟨a, heq, ha, ha ▸ h.attributes⟩

/-- `attributes::DecodedMessage::payload` -/
theorem decoded_message_payload_refines (m : attributes.DecodedMessage)
    (w : Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    ∃ p, attributes.DecodedMessage.impl.payload m = ok p ∧
      (p = m.payload ∧ p.map absBytes = w.payload) :=
  ok_of_spec (decoded_message_payload_spec m w h)

/-- `attributes::DecodedMessage::as_umessage` -/
theorem decoded_message_as_umessage_refines (m : attributes.DecodedMessage)
    (w : Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    ∃ r, attributes.DecodedMessage.impl.as_umessage m = ok r ∧
      (match r with
       | .Ok um => (∃ view, um.attributes = some view ∧ UAttributesRefRel view w.attributes) ∧
           um.payload.map absBytes = w.payload
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? w.attributes.kind = none) :=
  ok_of_spec (decoded_message_as_umessage_spec m w h)

/-- `attributes::DecodedMessage::eq` -/
theorem decoded_message_eq_refines (m1 m2 : attributes.DecodedMessage)
    (w1 w2 : Protobuf.WireMessage)
    (h1 : DecodedMessageRel m1 w1) (h2 : DecodedMessageRel m2 w2) :
    ∃ b, attributes.DecodedMessage.Insts.CoreCmpPartialEqDecodedMessage.eq m1 m2 = ok b ∧
      b = decide (w1 = w2) :=
  ok_of_spec (decoded_message_eq_spec m1 m2 w1 w2 h1 h2)

/-- `attributes::add_len` -/
theorem add_len_refines (total delta : Usize) :
    ∃ r, attributes.add_len total delta = ok r ∧
      (match r with
       | .Ok s => s.val = total.val + delta.val ∧ total.val + delta.val ≤ Usize.max ∧
           ∀ (a b : Bytes), a.length = total.val → b.length = delta.val → (a ++ b).length = s.val
       | .Err e => e = .OutputTooSmall ∧ Usize.max < total.val + delta.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (add_len_spec total delta)
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok s => exact ⟨hr.1, hr.2, fun a b ha hb => by simp [ha, hb, hr.1]⟩
  | Err e => exact hr

/-- `attributes::opt_uuid_len` -/
theorem opt_uuid_len_refines (id : Option up_core.uuid.UUID) :
    ∃ n, attributes.opt_uuid_len id = ok n ∧
      ((∀ key : UInt8,
        n.val = (((id.map absUuid).map (fun i => Protobuf.block key (Protobuf.uuid i))).getD []).length) ∧
       n.val ≤ 20) :=
  ok_of_spec (opt_uuid_len_spec id)

/-- `attributes::put_opt_uuid` -/
theorem put_opt_uuid_refines (out : Slice U8) (offset : Usize) (key : U8)
    (id : Option up_core.uuid.UUID) (hoff : offset.val ≤ out.length) :
    ∃ r, attributes.put_opt_uuid out offset key id = ok r ∧
      Emit true out offset.val
        (((id.map absUuid).map (fun i => Protobuf.block (UInt8.ofNat key.val) (Protobuf.uuid i))).getD []) r :=
  ok_of_spec (put_opt_uuid_spec out offset key id hoff)

/-- `attributes::opt_uuri_len` -/
theorem opt_uuri_len_refines (o : Option up_core.uri.UUri) (s : Option UUri)
    (h : match o, s with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) :
    ∃ r, attributes.opt_uuri_len o = ok r ∧
      (∃ n, r = some n ∧ n.val ≤ 149 ∧
        ∀ key : UInt8, n.val = ((s.map (fun u => Protobuf.block key (Protobuf.uri u))).getD []).length) :=
  ok_of_spec (opt_uuri_len_spec o s h)

/-- `attributes::put_opt_uuri` -/
theorem put_opt_uuri_refines (out : Slice U8) (offset : Usize) (key : U8)
    (o : Option up_core.uri.UUri) (s : Option UUri)
    (h : match o, s with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False)
    (hoff : offset.val ≤ out.length) :
    ∃ r, attributes.put_opt_uuri out offset key o = ok r ∧
      Emit true out offset.val
        ((s.map (fun u => Protobuf.block (UInt8.ofNat key.val) (Protobuf.uri u))).getD []) r :=
  ok_of_spec (put_opt_uuri_spec out offset key o s h hoff)

/-- `attributes::int32_scalar_len` -/
theorem int32_scalar_len_refines (v : I32) :
    ∃ n, attributes.int32_scalar_len v = ok n ∧
      ((∀ key : UInt8,
        n.val = (if absI32 v = 0 then ([] : Bytes) else key :: int32Bytes (absI32 v)).length) ∧
       n.val ≤ 11) :=
  ok_of_spec (int32_scalar_len_spec v)

/-- `attributes::put_int32_scalar` -/
theorem put_int32_scalar_refines (out : Slice U8) (offset : Usize) (key : U8) (v : I32)
    (hoff : offset.val ≤ out.length) :
    ∃ r, attributes.put_int32_scalar out offset key v = ok r ∧
      Emit true out offset.val
        (if absI32 v = 0 then ([] : Bytes) else UInt8.ofNat key.val :: int32Bytes (absI32 v)) r :=
  ok_of_spec (put_int32_scalar_spec out offset key v hoff)

/-- `attributes::opt_varint_len` -/
theorem opt_varint_len_refines (v : Option U64) :
    ∃ n, attributes.opt_varint_len v = ok n ∧
      ((∀ key : UInt8,
        n.val = ((v.map (fun x => key :: varint 10 x.val)).getD []).length) ∧
       n.val ≤ 11) :=
  ok_of_spec (opt_varint_len_spec v)

/-- `attributes::put_opt_varint` -/
theorem put_opt_varint_refines (out : Slice U8) (offset : Usize) (key : U8) (v : Option U64)
    (hoff : offset.val ≤ out.length) :
    ∃ r, attributes.put_opt_varint out offset key v = ok r ∧
      Emit true out offset.val
        ((v.map (fun x => UInt8.ofNat key.val :: varint 10 x.val)).getD []) r :=
  ok_of_spec (put_opt_varint_spec out offset key v hoff)

/-- `attributes::opt_utf8_len` -/
theorem opt_utf8_len_refines (text : Option (Slice U8)) :
    ∃ r, attributes.opt_utf8_len text = ok r ∧
      (match text with
       | none => r = .Ok 0#usize
       | some bs =>
         match Protobuf.string? (absBytes bs) with
         | none => r = .Err .InvalidUtf8
         | some s =>
           if bs.length < 2 ^ 31 then
             ∃ n, r = .Ok n ∧ ∀ key : UInt8, n.val = (Protobuf.block key s.toUTF8.toList).length
           else r = .Err .MessageTooLong) :=
  ok_of_spec (opt_utf8_len_spec text)

/-- `attributes::put_opt_block` -/
theorem put_opt_block_refines (out : Slice U8) (offset : Usize) (key : U8)
    (data : Option (Slice U8)) (hoff : offset.val ≤ out.length)
    (h31 : ∀ bs, data = some bs → bs.length < 2 ^ 31) :
    ∃ r, attributes.put_opt_block out offset key data = ok r ∧
      Emit true out offset.val
        ((data.map (fun bs => Protobuf.block (UInt8.ofNat key.val) (absBytes bs))).getD []) r :=
  ok_of_spec (put_opt_block_spec out offset key data hoff h31)

/-- `attributes::kind_wire_i32` -/
theorem kind_wire_i32_refines (k : Option up_core.attributes.kind.UMessageType) :
    ∃ r, attributes.kind_wire_i32 k = ok r ∧
      absI32 r = (UPProtocol.Basics.descriptor (absOptKind k)).1 :=
  ok_of_spec (kind_wire_i32_spec k)

/-- `attributes::opt_u32_to_u64` -/
theorem opt_u32_to_u64_refines (v : Option U32) :
    ∃ o, attributes.opt_u32_to_u64 v = ok o ∧
      (o.map (·.val) = v.map (·.val) ∧
       o.map (fun x => varint 10 x.val) = v.map (fun x => varint 5 x.val)) := by
  obtain ⟨o, h, h1, h2⟩ := ok_of_spec (opt_u32_to_u64_spec v)
  refine ⟨o, h, h1, ?_⟩
  cases v <;> cases o <;> simp_all only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
  rename_i x y
  have hlt := h2 y rfl
  exact varint_ten_eq_five x.val (by omega)

/-- `attributes::opt_commstatus_to_u64` -/
theorem opt_commstatus_to_u64_refines (v : Option up_core.status.UStatusCode) :
    ∃ o, attributes.opt_commstatus_to_u64 v = ok o ∧
      o.map (fun x => varint 10 x.val) = v.map (fun c => int32Bytes (absCode c)) :=
  ok_of_spec (opt_commstatus_to_u64_spec v)

/-- `attributes::opt_encoding_to_u64` -/
theorem opt_encoding_to_u64_refines (v : Option up_core.attributes.encoding.EncodingId) :
    ∃ o, attributes.opt_encoding_to_u64 v = ok o ∧
      (o.map (·.val) = v.map (·.val) ∧
       o.map (fun x => varint 10 x.val) = v.map (fun x => varint 5 x.val)) := by
  obtain ⟨o, h, h1, h2⟩ := ok_of_spec (opt_encoding_to_u64_spec v)
  refine ⟨o, h, h1, ?_⟩
  cases v <;> cases o <;> simp_all only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
  rename_i x y
  have hlt := h2 y rfl
  exact varint_ten_eq_five x.val (by omega)

/-- `attributes::encoded_uattributes_len` -/
theorem encoded_uattributes_len_refines (v : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (h : UAttributesRefRel v a) :
    ∃ r, attributes.encoded_uattributes_len v = ok r ∧
      (match r with
       | .Ok n => attributesRepresentable a = true ∧ n.val = (Protobuf.uattributes a).length
       | .Err .OutputTooSmall => attributesRepresentable a = true ∧
           Usize.max < (Protobuf.uattributes a).length
       | .Err .MessageTooLong => attributesRepresentable a = false
       | .Err _ => False) :=
  ok_of_spec (encoded_uattributes_len_spec v a h)

/-- `attributes::write_uattributes_at` -/
theorem write_uattributes_at_refines (v : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (h : UAttributesRefRel v a)
    (hrep : attributesRepresentable a = true)
    (out : Slice U8) (initial : Usize) (hinit : initial.val ≤ out.length) :
    ∃ r, attributes.write_uattributes_at v out initial = ok r ∧
      Emit true out initial.val (Protobuf.uattributes a) r :=
  ok_of_spec (write_uattributes_at_spec v a h hrep out initial hinit)

/-- `attributes::encode_uattributes` -/
theorem encode_uattributes_refines (v : up_core.attributes.header.UAttributesRef)
    (a : Protobuf.DecodedAttributes) (h : UAttributesRefRel v a) (out : Slice U8) :
    ∃ r, attributes.encode_uattributes v out = ok r ∧
      (match r with
       | (.Ok n, out') => ∃ bs, Protobuf.writeAttributes? a = some bs ∧
           n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
           Splice out out' 0 bs
       | (.Err e, out') => out' = out ∧
           (e = .OutputTooSmall → ∀ bs, Protobuf.writeAttributes? a = some bs → out.length < bs.length) ∧
           (e ≠ .OutputTooSmall → Protobuf.writeAttributes? a = none)) :=
  ok_of_spec (encode_uattributes_spec v a h out)

/-- `attributes::encode_umessage` -/
theorem encode_umessage_refines (m : up_core.attributes.header.UMessage)
    (w : Protobuf.WireMessage) (h : UMessageRel m w) (out : Slice U8) :
    ∃ r, attributes.encode_umessage m out = ok r ∧
      (match r with
       | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
           n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
           Splice out out' 0 bs
       | (.Err e, out') => out' = out ∧
           (e = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
           (e ≠ .OutputTooSmall → Protobuf.writeMessage? w = none)) :=
  ok_of_spec (encode_umessage_spec m w h out)

/-- `attributes::read_uint32_field` -/
theorem read_uint32_field_refines (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    ∃ r, attributes.read_uint32_field wt bs start = ok r ∧
      (r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
       (match r, uint32Step wt.val ((absBytes bs).drop start.val) with
        | .Ok (v, stop), .ok (sv, after) =>
            v.val = sv.val ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
            (absBytes bs).drop stop.val = after
        | .Err e, .error e' => absErr e = e'
        | _, _ => False) ∧
       Agrees (uint32Step wt.val ((absBytes bs).drop start.val))
         (if wt.val = 0 then
            (readVar 5 ((absBytes bs).drop start.val)).bind fun (n, rest) =>
              if h : n < 2 ^ 32 then some (⟨n, h⟩, rest) else none
          else none)) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := ok_of_spec (read_uint32_field_spec wt bs start hs)
  refine ⟨r, h, h1, h2, h3, h4, ?_⟩
  unfold uint32Step Messages.check
  by_cases h0 : wt.val = 0
  · simp only [h0, ↓reduceIte, Bind.bind, Except.bind]
    cases hrv : readVar 5 ((absBytes bs).drop start.val) with
    | none => simp [need, Agrees]
    | some p =>
      obtain ⟨n, rest⟩ := p
      by_cases hlt : n < 4294967296
      · simp [need, hlt, Agrees]
      · simp [need, hlt, Agrees]
  · simp [h0, Agrees, Bind.bind, Except.bind]

/-- `attributes::read_uuid_field` -/
theorem read_uuid_field_refines (prev : Option up_core.uuid.UUID) (wt : U8)
    (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, attributes.read_uuid_field prev wt bs start = ok r ∧
      (r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
       match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (ubs, after) =>
           readWordsGD ubs.length ((prev.map absUuid).getD ⟨0, 0⟩) ubs >>= fun id =>
             pure (id, after)) with
       | .Ok (u, stop), .ok (su, after) =>
           absUuid u = su ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
           (absBytes bs).drop stop.val = after
       | .Err e, .error e' => absErr e = e'
       | _, _ => False) :=
  ok_of_spec (read_uuid_field_spec prev wt bs start hs)

/-- `attributes::read_uri_submessage` -/
theorem read_uri_submessage_refines (d : uri.UriDescriptor) (outer : Slice U8)
    (prev : Option uri.UriFields) (sprev : Option Protobuf.Fields)
    (hprev : match prev, sprev with
      | none, none => True
      | some r, some f => UriFieldsRel (absDesc d) outer r f
      | _, _ => False)
    (wt : U8) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length)) :
    ∃ r, attributes.read_uri_submessage d prev wt bs start base = ok r ∧
      (r ≠ .Err .InvalidUuid ∧ r ≠ .Err .AuthorityTooLong ∧
       match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (ubs, after) =>
           fieldsGD (absDesc d) ubs.length (sprev.getD {}) ubs >>= fun f =>
             pure (f, after)) with
       | .Ok (uf, stop), .ok (sf, after) =>
           UriFieldsRel (absDesc d) outer uf sf ∧ start.val < stop.val ∧ stop.val ≤ bs.length ∧
           (absBytes bs).drop stop.val = after
       | .Err e, .error e' => absErr e = e'
       | _, _ => False) :=
  ok_of_spec (read_uri_submessage_spec d outer prev sprev hprev wt bs start base hs hbase hsub_outer)

/-- `attributes::read_utf8_field` -/
theorem read_utf8_field_refines (outer : Slice U8) (wt : U8) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length)) :
    ∃ r, attributes.read_utf8_field wt bs start base = ok r ∧
      (r ≠ .Err .OutOfRange ∧ r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid ∧
       r ≠ .Err .AuthorityTooLong ∧
       match r, (blockStep wt.val ((absBytes bs).drop start.val) >>= fun (sbs, after) =>
           need (Protobuf.string? sbs) >>= fun s => pure (s, after)) with
       | .Ok (span, stop), .ok (s, after) =>
           span.1.val ≤ span.2.val ∧ span.2.val ≤ outer.length ∧
           absRange outer span.1.val span.2.val = s.toUTF8.toList ∧
           start.val < stop.val ∧ stop.val ≤ bs.length ∧ (absBytes bs).drop stop.val = after
       | .Err e, .error e' => absErr e = e'
       | _, _ => False) :=
  ok_of_spec (read_utf8_field_spec outer wt bs start base hs hbase hsub_outer)

/-- `attributes::read_attributes_field` -/
theorem read_attributes_field_refines (d : uri.UriDescriptor) (outer : Slice U8)
    (acc : attributes.AttrFields) (a : Protobuf.WireAttributes)
    (key : tag.WireTag) (bs : Slice U8) (start base : Usize)
    (hs : start.val ≤ bs.length)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length))
    (hrel : AttrFieldsRel (absDesc d) outer acc a) :
    ∃ r, attributes.read_attributes_field d acc key bs start base = ok r ∧
      AttrStepOut (absDesc d) outer bs start.val r
        (attrFieldStep (absDesc d) a key.field_num.val key.kind.val ((absBytes bs).drop start.val)) :=
  ok_of_spec (read_attributes_field_spec d outer acc a key bs start base hs hbase hsub_outer hrel)

/-- `attributes::read_attributes_into` -/
theorem read_attributes_into_refines (d : uri.UriDescriptor) (outer : Slice U8)
    (acc : attributes.AttrFields) (a : Protobuf.WireAttributes)
    (bs : Slice U8) (base : Usize)
    (hbase : base.val + bs.length ≤ outer.length)
    (hsub_outer : absBytes bs = absRange outer base.val (base.val + bs.length))
    (hrel : AttrFieldsRel (absDesc d) outer acc a) :
    ∃ r, attributes.read_attributes_into d acc bs base = ok r ∧
      (AttrReadOut (absDesc d) outer r (readAttributesGD (absDesc d) bs.length a (absBytes bs)) ∧
       Agrees (readAttributesGD (absDesc d) bs.length a (absBytes bs))
         (Protobuf.readAttributes (absDesc d) bs.length a (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (read_attributes_into_spec d outer acc a bs base hbase hsub_outer hrel)
  exact ⟨r, h, hr, readAttributesGD_agrees (absDesc d) bs.length a (absBytes bs)⟩

/-- `attributes::resolve_span` -/
theorem resolve_span_refines (bs : Slice U8) (span : Option (Usize × Usize))
    (hb : ∀ p, span = some p → p.1.val ≤ p.2.val ∧ p.2.val ≤ bs.length) :
    ∃ r, attributes.resolve_span bs span = ok r ∧
      (∃ o, r = .Ok o ∧ o.map absBytes = span.map (fun p => absRange bs p.1.val p.2.val) ∧
        o.bind (fun sl => Protobuf.string? (absBytes sl)) =
          span.bind (fun p => Protobuf.string? (absRange bs p.1.val p.2.val))) := by
  obtain ⟨r, h, o, ho, hmap⟩ := ok_of_spec (resolve_span_spec bs span hb)
  refine ⟨r, h, o, ho, hmap, ?_⟩
  cases span <;> cases o <;> simp_all

/-- `attributes::convert_opt_uri` -/
theorem convert_opt_uri_refines (d : uri.UriDescriptor) (outer : Slice U8)
    (rf : Option uri.UriFields) (sf : Option Protobuf.Fields)
    (hrel : match rf, sf with
      | none, none => True
      | some r, some f => UriFieldsRel (absDesc d) outer r f
      | _, _ => False) :
    ∃ r, attributes.convert_opt_uri d outer rf = ok r ∧
      (match sf.mapM (Protobuf.convert? (absDesc d)) with
       | none => r = .Err .Malformed
       | some ou =>
         match ou with
         | none => r = .Ok none
         | some u =>
           if u.authorityName.toUTF8.toList.length ≤ 128 then
             ∃ ru, r = .Ok (some ru) ∧ UUriRel ru u
           else r = .Err .AuthorityTooLong) :=
  ok_of_spec (convert_opt_uri_spec d outer rf sf hrel)

/-- `attributes::finalize_attributes` -/
theorem finalize_attributes_refines (d : uri.UriDescriptor) (outer : Slice U8)
    (fields : attributes.AttrFields) (wa : Protobuf.WireAttributes)
    (hrel : AttrFieldsRel (absDesc d) outer fields wa) :
    ∃ r, attributes.finalize_attributes d outer fields = ok r ∧
      ((∀ dec, r = .Ok dec → ∃ a, Protobuf.finalizeAttributes (absDesc d) wa = some a ∧
         DecodedAttributesRel dec a ∧ attrsAuthoritiesFit a = true) ∧
       (r = .Err .AuthorityTooLong → wireHasLongAuthority (absDesc d) wa) ∧
       (r = .Err .Malformed → Protobuf.finalizeAttributes (absDesc d) wa = none) ∧
       r ≠ .Err .OutOfRange ∧ r ≠ .Err .GroupDepthExceeded ∧ r ≠ .Err .InvalidUuid) :=
  ok_of_spec (finalize_attributes_spec d outer fields wa hrel)

/-- `attributes::finalize_into_owned_attributes` -/
theorem finalize_into_owned_attributes_refines {T R : Usize}
    (d : uri.UriDescriptor) (outer : Slice U8)
    (fields : attributes.AttrFields) (wa : Protobuf.WireAttributes)
    (out : up_core.attributes.owned.UAttributes T R)
    (hrel : AttrFieldsRel (absDesc d) outer fields wa) :
    ∃ r, attributes.finalize_into_owned_attributes d outer fields out = ok r ∧
      (match r with
       | (.Ok _, out') =>
           ∃ a, Protobuf.finalizeAttributes (absDesc d) wa = some a ∧
             attrsAuthoritiesFit a = true ∧
             (UPProtocol.Basics.kind? a.kind).isSome = true ∧
             ownedCapsFit T R a = true ∧
             OwnedAttributesRel out' a
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8) ∧
           (∀ a, Protobuf.finalizeAttributes (absDesc d) wa = some a →
             attrsAuthoritiesFit a = false ∨
             UPProtocol.Basics.kind? a.kind = none ∨
             ownedCapsFit T R a = false)) :=
  ok_of_spec (finalize_into_owned_attributes_spec d outer fields wa out hrel)

/-- `attributes::decode_uattributes_into` -/
theorem decode_uattributes_into_refines {T R : Usize}
    (d : uri.UriDescriptor) (bytes : Slice U8)
    (out : up_core.attributes.owned.UAttributes T R) :
    ∃ r, attributes.decode_uattributes_into d bytes out = ok r ∧
      (match r with
       | (.Ok _, decoded) =>
           ∃ a, uattributesGD (absDesc d) (absBytes bytes) = .ok a ∧
             Protobuf.uattributes? (absDesc d) (absBytes bytes) = some a ∧
             attrsAuthoritiesFit a = true ∧
             (UPProtocol.Basics.kind? a.kind).isSome = true ∧
             ownedCapsFit T R a = true ∧
             OwnedAttributesRel decoded a
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (∀ a, uattributesGD (absDesc d) (absBytes bytes) = .ok a →
             attrsAuthoritiesFit a = false ∨
             UPProtocol.Basics.kind? a.kind = none ∨
             ownedCapsFit T R a = false)) :=
  ok_of_spec (decode_uattributes_into_spec d bytes out)

/-- `attributes::decode_uattributes` -/
theorem decode_uattributes_refines (d : uri.UriDescriptor) (bs : Slice U8) :
    ∃ r, attributes.decode_uattributes d bs = ok r ∧
      ((∀ dec, r = .Ok dec → ∃ a, uattributesGD (absDesc d) (absBytes bs) = .ok a ∧
         Protobuf.uattributes? (absDesc d) (absBytes bs) = some a ∧
         DecodedAttributesRel dec a ∧ attrsAuthoritiesFit a = true) ∧
       (r = .Err .AuthorityTooLong →
         ∃ wa, readAttributesGD (absDesc d) bs.length {} (absBytes bs) = .ok wa ∧
           wireHasLongAuthority (absDesc d) wa) ∧
       (r = .Err .Malformed → uattributesGD (absDesc d) (absBytes bs) = .error .malformed ∧
         Protobuf.uattributes? (absDesc d) (absBytes bs) = none) ∧
       (r = .Err .OutOfRange → uattributesGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
         Protobuf.uattributes? (absDesc d) (absBytes bs) = none) ∧
       (r = .Err .GroupDepthExceeded → uattributesGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
       r ≠ .Err .InvalidUuid) :=
  ok_of_spec (decode_uattributes_spec d bs)

/-- `attributes::read_message_fields` -/
theorem read_message_fields_refines (d : uri.UriDescriptor) (bs : Slice U8) :
    ∃ r, attributes.read_message_fields d attributes.AttrFields.impl.EMPTY bs = ok r ∧
      (MsgReadOut (absDesc d) bs r
        (readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs)) ∧
       Agrees (readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs))
         (Protobuf.readMessage (absDesc d) bs.length ({}, none) (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (read_message_fields_spec d bs)
  exact ⟨r, h, hr, readMessageGD_agrees (absDesc d) bs.length ({}, none) (absBytes bs)⟩

/-- `attributes::decode_umessage` -/
theorem decode_umessage_refines (d : uri.UriDescriptor) (bs : Slice U8) :
    ∃ r, attributes.decode_umessage d bs = ok r ∧
      ((∀ dec, r = .Ok dec → ∃ w, umessageGD (absDesc d) (absBytes bs) = .ok w ∧
         Protobuf.umessage? (absDesc d) (absBytes bs) = some w ∧
         DecodedMessageRel dec w ∧ attrsAuthoritiesFit w.attributes = true) ∧
       (r = .Err .AuthorityTooLong →
         ∃ wa pay, readMessageGD (absDesc d) bs.length ({}, none) (absBytes bs) = .ok (wa, pay) ∧
           wireHasLongAuthority (absDesc d) wa) ∧
       (r = .Err .Malformed → umessageGD (absDesc d) (absBytes bs) = .error .malformed ∧
         Protobuf.umessage? (absDesc d) (absBytes bs) = none) ∧
       (r = .Err .OutOfRange → umessageGD (absDesc d) (absBytes bs) = .error .outOfRange ∧
         Protobuf.umessage? (absDesc d) (absBytes bs) = none) ∧
       (r = .Err .GroupDepthExceeded → umessageGD (absDesc d) (absBytes bs) = .error .depthExceeded) ∧
       r ≠ .Err .InvalidUuid) :=
  ok_of_spec (decode_umessage_spec d bs)

/-! ## `codec.rs` (`ProtobufAttributesCodec`, `OwnedMessage`, `ProtobufMessageCodec`) -/

/-- `codec::ProtobufAttributesCodec::clone` -/
theorem protobuf_attributes_codec_clone_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    ∃ r, codec.ProtobufAttributesCodec.Insts.CoreCloneClone.clone c = ok r ∧
      (r = c ∧ ∀ bs : Bytes, Protobuf.uattributes? (absDesc r.descriptor) bs =
        Protobuf.uattributes? (absDesc c.descriptor) bs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (protobuf_attributes_codec_clone_spec c)
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

/-- `codec::ProtobufAttributesCodec::new` -/
theorem protobuf_attributes_codec_new_refines (T R : Usize) (d : uri.UriDescriptor) :
    ∃ c, codec.ProtobufAttributesCodec.impl.new T R d = ok c ∧
      (c.descriptor = d ∧ ∀ bs : Bytes, Protobuf.uattributes? (absDesc c.descriptor) bs =
        Protobuf.uattributes? (absDesc d) bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_attributes_codec_new_spec T R d)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufAttributesCodec::CURRENT` -/
theorem protobuf_attributes_codec_current_refines (T R : Usize) :
    ∃ c, codec.ProtobufAttributesCodec.impl.CURRENT T R = ok c ∧
      (absDesc c.descriptor = .current ∧
       ∀ bs : Bytes, Protobuf.uattributes? (absDesc c.descriptor) bs = Protobuf.uattributes? .current bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_attributes_codec_current_spec T R)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufAttributesCodec::PACKED_ADAPTER` -/
theorem protobuf_attributes_codec_packed_adapter_refines (T R : Usize) :
    ∃ c, codec.ProtobufAttributesCodec.impl.PACKED_ADAPTER T R = ok c ∧
      (absDesc c.descriptor = .packedAdapter ∧
       ∀ bs : Bytes, Protobuf.uattributes? (absDesc c.descriptor) bs =
         Protobuf.uattributes? .packedAdapter bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_attributes_codec_packed_adapter_spec T R)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufAttributesCodec::descriptor` -/
theorem protobuf_attributes_codec_descriptor_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    ∃ d, codec.ProtobufAttributesCodec.impl.descriptor c = ok d ∧
      (d = c.descriptor ∧ ∀ bs : Bytes, Protobuf.uattributes? (absDesc d) bs =
        Protobuf.uattributes? (absDesc c.descriptor) bs) := by
  obtain ⟨d, h, hd⟩ := ok_of_spec (protobuf_attributes_codec_descriptor_spec c)
  exact ⟨d, h, hd, fun _ => by rw [hd]⟩

/-- `codec::ProtobufAttributesCodec::eq` -/
theorem protobuf_attributes_codec_eq_refines {T R : Usize}
    (a b : codec.ProtobufAttributesCodec T R) :
    ∃ r, codec.ProtobufAttributesCodec.Insts.CoreCmpPartialEqProtobufAttributesCodec.eq a b = ok r ∧
      r = decide (absDesc a.descriptor = absDesc b.descriptor) :=
  ok_of_spec (protobuf_attributes_codec_eq_spec a b)

/-- `codec::ProtobufAttributesCodec::wire_format` -/
theorem protobuf_attributes_codec_wire_format_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    ∃ id, codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  ok_of_spec (protobuf_attributes_codec_wire_format_spec c)

/-- `codec::ProtobufAttributesCodec::encode` -/
theorem protobuf_attributes_codec_encode_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R)
    (msg : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel msg a) (out : Slice U8) :
    ∃ r, codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.encode c msg out = ok r ∧
      (match absDesc c.descriptor with
       | .current =>
         match r with
         | (.Ok n, out') => ∃ bs, Protobuf.writeAttributes? a = some bs ∧
             n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
             Splice out out' 0 bs
         | (.Err e, out') => out' = out ∧
             (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
             (absCode e = 8 → ∀ bs, Protobuf.writeAttributes? a = some bs → out.length < bs.length) ∧
             (absCode e ≠ 8 → Protobuf.writeAttributes? a = none)
       | .packedAdapter =>
         ∃ e, r = (.Err e, out) ∧ absCode e = 12) :=
  ok_of_spec (protobuf_attributes_codec_encode_spec c msg a h out)

/-- `codec::ProtobufAttributesCodec::decode_into` -/
theorem protobuf_attributes_codec_decode_into_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) (bytes : Slice U8)
    (out : up_core.attributes.owned.UAttributes T R) :
    ∃ r, codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.decode_into c bytes out = ok r ∧
      (match r with
       | (.Ok _, decoded) =>
           ∃ a, uattributesGD (absDesc c.descriptor) (absBytes bytes) = .ok a ∧
             Protobuf.uattributes? (absDesc c.descriptor) (absBytes bytes) = some a ∧
             attrsAuthoritiesFit a = true ∧
             (UPProtocol.Basics.kind? a.kind).isSome = true ∧
             ownedCapsFit T R a = true ∧
             OwnedAttributesRel decoded a
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (∀ a, uattributesGD (absDesc c.descriptor) (absBytes bytes) = .ok a →
             attrsAuthoritiesFit a = false ∨
             UPProtocol.Basics.kind? a.kind = none ∨
             ownedCapsFit T R a = false)) :=
  ok_of_spec (protobuf_attributes_codec_decode_into_spec c bytes out)

/-- `codec::OwnedMessage::empty` -/
theorem owned_message_empty_refines (T R P : Usize) :
    ∃ o, codec.OwnedMessage.impl.empty T R P = ok o ∧
      OwnedMessageRel o { attributes := {}, payload := none } :=
  ok_of_spec (owned_message_empty_spec T R P)

/-- `codec::OwnedMessage::EMPTY` -/
theorem owned_message_EMPTY_refines (T R P : Usize) :
    ∃ o, codec.OwnedMessage.impl.EMPTY T R P = ok o ∧
      OwnedMessageRel o { attributes := {}, payload := none } :=
  ok_of_spec (owned_message_EMPTY_spec T R P)

/-- `codec::OwnedMessage::attributes` -/
theorem owned_message_attributes_refines {T R P : Usize}
    (o : codec.OwnedMessage T R P) (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    ∃ u, codec.OwnedMessage.impl.attributes o = ok u ∧
      (u = o.attributes ∧ OwnedAttributesRel u w.attributes) :=
  ok_of_spec (owned_message_attributes_spec o w h)

/-- `codec::OwnedMessage::payload` -/
theorem owned_message_payload_refines {T R P : Usize}
    (o : codec.OwnedMessage T R P) (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    ∃ p, codec.OwnedMessage.impl.payload o = ok p ∧ p.map absBytes = w.payload :=
  ok_of_spec (owned_message_payload_spec o w h)

/-- `codec::OwnedMessage::as_umessage` -/
theorem owned_message_as_umessage_refines {T R P : Usize}
    (o : codec.OwnedMessage T R P) (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    ∃ m, codec.OwnedMessage.impl.as_umessage o = ok m ∧ UMessageRel m w :=
  ok_of_spec (owned_message_as_umessage_spec o w h)

/-- `codec::OwnedMessage::copy_from_umessage` -/
theorem owned_message_copy_from_umessage_refines {T R P : Usize}
    (self : codec.OwnedMessage T R P)
    (msg : up_core.attributes.header.UMessage) (w : Protobuf.WireMessage)
    (h : UMessageRel msg w) :
    ∃ r, codec.OwnedMessage.impl.copy_from_umessage self msg = ok r ∧
      (match r with
       | (.Ok _, out') => OwnedMessageRel out' w
       | (.Err e, out') => out' = self ∧ absCode e = 8 ∧
           (ownedCapsFit T R w.attributes = false ∨ ∃ p, w.payload = some p ∧ P.val < p.length)) :=
  ok_of_spec (owned_message_copy_from_umessage_spec self msg w h)

/-- `codec::OwnedMessage::eq` -/
theorem owned_message_eq_refines {T R P : Usize}
    (o1 o2 : codec.OwnedMessage T R P) (w1 w2 : Protobuf.WireMessage)
    (h1 : OwnedMessageRel o1 w1) (h2 : OwnedMessageRel o2 w2) :
    ∃ b, codec.OwnedMessage.Insts.CoreCmpPartialEqOwnedMessage.eq o1 o2 = ok b ∧
      b = decide (w1 = w2) :=
  ok_of_spec (owned_message_eq_spec o1 o2 w1 w2 h1 h2)

/-- `codec::ProtobufMessageCodec::clone` -/
theorem protobuf_message_codec_clone_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    ∃ r, codec.ProtobufMessageCodec.Insts.CoreCloneClone.clone c = ok r ∧
      (r = c ∧ ∀ bs : Bytes, Protobuf.umessage? (absDesc r.descriptor) bs =
        Protobuf.umessage? (absDesc c.descriptor) bs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (protobuf_message_codec_clone_spec c)
  exact ⟨r, h, hr, fun _ => by rw [hr]⟩

/-- `codec::ProtobufMessageCodec::new` -/
theorem protobuf_message_codec_new_refines (T R P : Usize) (d : uri.UriDescriptor) :
    ∃ c, codec.ProtobufMessageCodec.impl.new T R P d = ok c ∧
      (c.descriptor = d ∧ ∀ bs : Bytes, Protobuf.umessage? (absDesc c.descriptor) bs =
        Protobuf.umessage? (absDesc d) bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_message_codec_new_spec T R P d)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufMessageCodec::CURRENT` -/
theorem protobuf_message_codec_current_refines (T R P : Usize) :
    ∃ c, codec.ProtobufMessageCodec.impl.CURRENT T R P = ok c ∧
      (absDesc c.descriptor = .current ∧
       ∀ bs : Bytes, Protobuf.umessage? (absDesc c.descriptor) bs = Protobuf.umessage? .current bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_message_codec_current_spec T R P)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufMessageCodec::PACKED_ADAPTER` -/
theorem protobuf_message_codec_packed_adapter_refines (T R P : Usize) :
    ∃ c, codec.ProtobufMessageCodec.impl.PACKED_ADAPTER T R P = ok c ∧
      (absDesc c.descriptor = .packedAdapter ∧
       ∀ bs : Bytes, Protobuf.umessage? (absDesc c.descriptor) bs =
         Protobuf.umessage? .packedAdapter bs) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (protobuf_message_codec_packed_adapter_spec T R P)
  exact ⟨c, h, hc, fun _ => by rw [hc]⟩

/-- `codec::ProtobufMessageCodec::descriptor` -/
theorem protobuf_message_codec_descriptor_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    ∃ d, codec.ProtobufMessageCodec.impl.descriptor c = ok d ∧
      (d = c.descriptor ∧ ∀ bs : Bytes, Protobuf.umessage? (absDesc d) bs =
        Protobuf.umessage? (absDesc c.descriptor) bs) := by
  obtain ⟨d, h, hd⟩ := ok_of_spec (protobuf_message_codec_descriptor_spec c)
  exact ⟨d, h, hd, fun _ => by rw [hd]⟩

/-- `codec::ProtobufMessageCodec::eq` -/
theorem protobuf_message_codec_eq_refines {T R P : Usize}
    (a b : codec.ProtobufMessageCodec T R P) :
    ∃ r, codec.ProtobufMessageCodec.Insts.CoreCmpPartialEqProtobufMessageCodec.eq a b = ok r ∧
      r = decide (absDesc a.descriptor = absDesc b.descriptor) :=
  ok_of_spec (protobuf_message_codec_eq_spec a b)

/-- `codec::ProtobufMessageCodec::wire_format` -/
theorem protobuf_message_codec_wire_format_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    ∃ id, codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  ok_of_spec (protobuf_message_codec_wire_format_spec c)

/-- `codec::ProtobufMessageCodec::encode` -/
theorem protobuf_message_codec_encode_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P)
    (msg : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) (h : OwnedMessageRel msg w) (out : Slice U8) :
    ∃ r, codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.encode c msg out = ok r ∧
      (match absDesc c.descriptor with
       | .current =>
         match r with
         | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
             n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
             Splice out out' 0 bs
         | (.Err e, out') => out' = out ∧
             (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
             (absCode e = 8 → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
             (absCode e ≠ 8 → Protobuf.writeMessage? w = none)
       | .packedAdapter =>
         ∃ e, r = (.Err e, out) ∧ absCode e = 12) :=
  ok_of_spec (protobuf_message_codec_encode_spec c msg w h out)

/-- `codec::ProtobufMessageCodec::decode_into` -/
theorem protobuf_message_codec_decode_into_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) (bytes : Slice U8)
    (out : codec.OwnedMessage T R P) :
    ∃ r, codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.decode_into c bytes out = ok r ∧
      (match r with
       | (.Ok _, decoded) =>
           ∃ w, umessageGD (absDesc c.descriptor) (absBytes bytes) = .ok w ∧
             Protobuf.umessage? (absDesc c.descriptor) (absBytes bytes) = some w ∧
             attrsAuthoritiesFit w.attributes = true ∧
             (UPProtocol.Basics.kind? w.attributes.kind).isSome = true ∧
             ownedCapsFit T R w.attributes = true ∧
             w.payload.all (fun p => decide (p.length ≤ P.val)) = true ∧
             OwnedMessageRel decoded w
       | (.Err e, out') =>
           out' = out ∧
           (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
           (∀ w, umessageGD (absDesc c.descriptor) (absBytes bytes) = .ok w →
             attrsAuthoritiesFit w.attributes = false ∨
             UPProtocol.Basics.kind? w.attributes.kind = none ∨
             ownedCapsFit T R w.attributes = false ∨
             ∃ p, w.payload = some p ∧ P.val < p.length)) :=
  ok_of_spec (protobuf_message_codec_decode_into_spec c bytes out)

end UpWireProtobufCore.Headline
