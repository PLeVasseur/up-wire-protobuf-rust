-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Anchors

/-! Each Rust function of `up-wire-protobuf-core` returns successfully in Aeneas (no panic,
overflow or divergence) and satisfies its full postcondition, including every failure result.

Every statement is anchored to a definition from the pinned `UPProtocol.Spec.Basics.Proto`
module (`readVar`, `readU64`, `readBlock`, `varint`, `keyValid`, `maxField`, `skipGroups`,
`skipFieldValue`, `Bytes`); the A01 gate of `check-proofs` checks the anchor, and
`UpWireProtobufCore.Witness` instantiates every theorem on concrete arguments. The bridge lemmas
are in `UpWireProtobufCore.Anchors`. -/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics
open UPProtocol.Basics.Proto (readVar readU64 readBlock keyValid maxField varint)

namespace UpWireProtobufCore.Headline

/-- `skip::GroupStackLimit::clone` -/
theorem groupstacklimit_clone_refines (x : skip.GroupStackLimit) :
    ∃ r, skip.GroupStackLimit.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (L rest : Proto.Bytes), scanResult L (.Err r) ≠ some (.remainder rest)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (groupstacklimit_clone_spec x)
  exact ⟨r, h, hr, fun L rest => scanResult_err L r rest⟩

/-- `skip::store_field` -/
theorem store_field_refines {N : Usize} (buf : Array U32 N) (i : Usize) (b : U32) :
    ∃ r, skip.store_field buf i b = ok r ∧ (r.val = buf.val.set i.val b ∧
      (i.val < N.val → ∀ fuel (xs : Proto.Bytes),
        Proto.skipGroups fuel ((r.val.take (i.val + 1)).reverse.map (·.val)) xs =
          Proto.skipGroups fuel (b.val :: (buf.val.take i.val).reverse.map (·.val)) xs)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (store_field_spec buf i b)
  refine ⟨r, h, hr, fun hi fuel xs => ?_⟩
  rw [hr, push_set buf.val (·.val) i.val b (by simpa using hi)]

/-- `skip::skip_fixed` -/
theorem skip_fixed_refines (wt : U8) (body : Slice U8) (h0 : wt.val ≠ 0) (h2 : wt.val ≠ 2) :
    ∃ o, skip.skip_fixed wt body = ok o ∧ ((∀ field, wt.val ≠ 3 →
        o.map (fun n => (absBytes body).drop n.val) =
          Proto.skipFieldValue field wt.val (absBytes body)) ∧
      (wt.val = 3 → o = none) ∧ ∀ n ∈ o, n.val ≤ body.length) := by
  obtain ⟨o, h, hv, hb⟩ := ok_of_spec (skip_fixed_spec wt body h0 h2)
  exact ⟨o, h, (valueRest_anchor hv).1, (valueRest_anchor hv).2, hb⟩

/-- `skip::skip_value` -/
theorem skip_value_refines (wt : U8) (body : Slice U8) :
    ∃ o, skip.skip_value wt body = ok o ∧ ((∀ field, wt.val ≠ 3 →
        o.map (fun n => (absBytes body).drop n.val) =
          Proto.skipFieldValue field wt.val (absBytes body)) ∧
      (wt.val = 3 → o = none) ∧ ∀ n ∈ o, n.val ≤ body.length) := by
  obtain ⟨o, h, hv, hb⟩ := ok_of_spec (skip_value_spec wt body)
  exact ⟨o, h, (valueRest_anchor hv).1, (valueRest_anchor hv).2, hb⟩

/-- `skip::skip_field`: `GD-1` `skipFieldValue`, which is the pinned `Proto.skipFieldValue` on
every run that stays within 64 open groups and the distinct depth error otherwise. -/
theorem skip_field_refines (field : U32) (wt : U8) (bs : Slice U8) :
    ∃ r, skip.skip_field field wt bs = ok r ∧
      (scanResult (absBytes bs) r = GD1.skipFieldValue field.val wt.val (absBytes bs) ∧
      (if wt.val = 3 ∧ GD1.fits bs.length [field.val] (absBytes bs) = false
       then r = .Err .GroupDepthExceeded
       else scanResult (absBytes bs) r =
         (Proto.skipFieldValue field.val wt.val (absBytes bs)).map GD1.Scan.remainder) ∧
      ∀ p, r = .Ok p → p.val ≤ bs.length) := by
  obtain ⟨r, h, hs, hb⟩ := ok_of_spec (skip_field_spec field wt bs)
  obtain ⟨r', h', hf⟩ := field_frozen field wt bs
  have hr : r' = r := by rw [h] at h'; simpa using h'.symm
  subst hr
  exact ⟨r', h, hs, hf, hb⟩

/-- `skip::skip_group`: `GD-1` `skipGroups len [field]`, which is the pinned `Proto.skipGroups`
on every run that stays within 64 open groups and the distinct depth error otherwise. -/
theorem skip_group_refines (field : U32) (bs : Slice U8) :
    ∃ r, skip.skip_group field bs = ok r ∧ (scanResult (absBytes bs) r =
        GD1.skipGroups bs.length [field.val] (absBytes bs) ∧
      (if GD1.fits bs.length [field.val] (absBytes bs)
       then scanResult (absBytes bs) r =
         (Proto.skipGroups bs.length [field.val] (absBytes bs)).map GD1.Scan.remainder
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

/-- `tag::WireTag::field_number`: on a well-formed key (as built by the checked constructors),
the field number is the key's upper bits and `keyValid` bounds it. -/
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

/-- `tag::WireTag::wire_type`: on a well-formed key the code is the key's low three bits, and a
reserved code is undecodable for the pinned `Proto.skipFieldValue`. -/
theorem wire_type_refines (k : tag.WireTag) :
    ∃ r, tag.WireTag.impl.wire_type k = ok r ∧ (r = k.kind ∧
      (k.raw.val = k.field_num.val * 8 + k.kind.val → k.kind.val < 8 → r.val = k.raw.val % 8) ∧
      ∀ f (xs : Proto.Bytes), 6 ≤ r.val → Proto.skipFieldValue f r.val xs = none) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wire_type_spec k)
  refine ⟨r, h, hr, fun hraw hk => by subst hr; omega, fun f xs h6 => skipFieldValue_reserved f _ xs h6⟩

/-- `tag::WireTag::raw_key`: a well-formed key is `keyValid`. -/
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
      ∀ f (xs : Proto.Bytes), Proto.skipFieldValue f (wireCode r) xs =
        Proto.skipFieldValue f (wireCode x) xs) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (wiretype_clone_spec x)
  exact ⟨r, h, hr, fun f xs => by rw [hr]⟩

/-- `tag::WireType::from_raw`: exactly the six defined codes; every refused code is undecodable
for the pinned `Proto.skipFieldValue`. -/
theorem from_raw_refines (code : U8) :
    ∃ r, tag.WireType.impl.from_raw code = ok r ∧
      (r.map wireCode = (if code.val < 6 then some code.val else none) ∧
      (r = none → ∀ f (xs : Proto.Bytes), Proto.skipFieldValue f code.val xs = none)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (from_raw_spec code)
  refine ⟨r, h, hr, fun hn f xs => skipFieldValue_reserved f _ xs ?_⟩
  rw [hn] at hr
  by_contra hlt
  simp [show code.val < 6 by omega] at hr

/-- `tag::WireType::as_raw`: the code forms a valid key with every field number in range. -/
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

/-- `varint::VarintError::clone` -/
theorem varinterror_clone_refines (x : varint.VarintError) :
    ∃ r, varint.VarintError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ L : Proto.Bytes, uint32Result L (.Err r) = uint32Result L (.Err x)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (varinterror_clone_spec x)
  exact ⟨r, h, hr, fun L => by rw [hr]⟩

/-- `varint::read_bounded_varint` -/
theorem read_bounded_varint_refines (bs : Slice U8) (k : Usize) (hk : k.val ≤ 10) :
    ∃ r, varint.read_bounded_varint bs k = ok r ∧ VarAgree (absBytes bs) r (readVar k.val (absBytes bs)) :=
  ok_of_spec (read_bounded_varint_spec bs k hk)

/-- `varint::read_varint` -/
theorem read_varint_refines (bs : Slice U8) :
    ∃ o, varint.read_varint bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readU64 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length) :=
  ok_of_spec (read_varint_spec bs)

/-- `varint::read_varint_at_most_five_bytes` -/
theorem read_varint_at_most_five_bytes_refines (bs : Slice U8) :
    ∃ o, varint.read_varint_at_most_five_bytes bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readVar 5 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧ p.1.val < 2 ^ 35) :=
  ok_of_spec (read_varint_at_most_five_bytes_spec bs)

/-- `varint::store_byte`: one slot written; within range it appends one spec byte to the prefix. -/
theorem store_byte_refines {N : Usize} (buf : Array U8 N) (i : Usize) (b : U8) :
    ∃ r, varint.store_byte buf i b = ok r ∧ (r.val = buf.val.set i.val b ∧
      ∀ pre : Proto.Bytes, (buf.val.take i.val).map (fun x => UInt8.ofNat x.val) = pre →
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

/-- `varint::read_length_delimited` -/
theorem read_length_delimited_refines (bs : Slice U8) :
    ∃ o, varint.read_length_delimited bs = ok o ∧ (o.map (fun p => (((absBytes bs).drop p.1.val).take p.2.val,
        ((absBytes bs).drop p.1.val).drop p.2.val)) = readBlock (absBytes bs) ∧
      ∀ p ∈ o, 0 < p.1.val ∧ p.1.val + p.2.val ≤ bs.length) :=
  ok_of_spec (read_length_delimited_spec bs)

end UpWireProtobufCore.Headline
