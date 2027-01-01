-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Uri

/-!
# Headline Refinement Theorems — `UpWireProtobufCore.Headline`

Every extracted function in `UpWireProtobufCore.Funs` (and `FunsExternal`) returns successfully
in Aeneas and meets its stated postcondition anchored directly against the live pinned
`up-spec-lean4` `v0.12.1` (`UPProtocol.Spec.Basics.{UUID,UStatus,UUri}` and
`UPProtocol.Spec.Wires.Protobuf`). `UpWireProtobufCore.Witness` instantiates every headline
theorem on concrete extracted arguments.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires
open UPProtocol.Wires.Protobuf (readVar readU64 readBlock keyValid maxField varint little takeWord)
open UpWireProtobufCore.Messages (Agrees anyValidGD statusGD writeStatusGD Decoded)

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
           (e ≠ .GroupDepthExceeded → Protobuf.anyValid (absBytes detail) = false)) := by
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
             (e ≠ .GroupDepthExceeded → Protobuf.anyValid (absBytes detail) = false)) := by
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

end UpWireProtobufCore.Headline
