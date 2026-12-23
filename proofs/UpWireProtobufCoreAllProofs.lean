-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Anchors
import UpWireProtobufCore.UuidEncode
import UpWireProtobufCore.StatusEncode

/-! Each extracted function covered by the A01 table returns successfully in Aeneas
and meets its stated postcondition, including modeled refusals. The statements refer
to the pinned `UPProtocol.Spec.Basics.Proto` and `UPProtocol.Spec.Basics.UUID` modules.
`UpWireProtobufCore.Witness` instantiates the headlines on concrete arguments.

Outside A01, `encodeStatus_atomic` and `details_all` prove the hand transcriptions of
`encode_status` and detail collection. Correspondence with the Rust loops is reviewed
manually. `DecodedStatus::message`, `DecodedStatus::to_status` and caller-only trait
implementations are outside extraction. No theorem here proves the Rust string
conversion, slot filling or equality implementations. -/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics
open UPProtocol.Basics.Proto (readVar readU64 readBlock keyValid maxField varint little takeWord)
open UpWireProtobufCore.Messages (Agrees anyValidGD statusGD writeStatusGD Decoded)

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

/-! ## C3: the `up-core` items, `message.rs` and the `UUID` codec -/

/-- `up_core::status::UStatusCode::from_raw`: the open signed code is kept as the spec
`UStatus.code`. -/
theorem ustatuscode_from_raw_refines (raw : I32) :
    ∃ c, up_core.status.UStatusCode.impl.from_raw raw = ok c ∧
      ((({ code := absCode c } : Proto.UStatus).code = Int32.ofInt raw.val) ∧ c.raw = raw) := by
  obtain ⟨c, h, hc⟩ := ok_of_spec (ustatuscode_from_raw_spec raw)
  exact ⟨c, h, by simp [absCode, hc], hc⟩

/-- `up_core::status::UStatusCode::raw_code`: the signed number of the spec `UStatus.code`. -/
theorem ustatuscode_raw_code_refines (c : up_core.status.UStatusCode) :
    ∃ r, up_core.status.UStatusCode.impl.raw_code c = ok r ∧
      (r = c.raw ∧ (({ code := absCode c } : Proto.UStatus).code).toInt = r.val) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (ustatuscode_raw_code_spec c)
  exact ⟨r, h, hr, by subst hr; simp [absCode]⟩

/-- `up_core::uuid::UUID::from_words`: the spec `UUID` with these words. -/
theorem from_words_refines (m l : U64) :
    ∃ u, up_core.uuid.UUID.impl.from_words m l = ok u ∧
      ((absUuid u).msb.val = m.val ∧ (absUuid u).lsb.val = l.val) :=
  ok_of_spec (from_words_spec m l)

/-- `up_core::uuid::UUID::msb`: the spec `UUID.msb`. -/
theorem msb_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.msb u = ok r ∧ (r = msbWord u ∧ r.val = (absUuid u).msb.val) :=
  ok_of_spec (msb_spec u)

/-- `up_core::uuid::UUID::lsb`: the spec `UUID.lsb`. -/
theorem lsb_refines (u : up_core.uuid.UUID) :
    ∃ r, up_core.uuid.UUID.impl.lsb u = ok r ∧ (r = lsbWord u ∧ r.val = (absUuid u).lsb.val) :=
  ok_of_spec (lsb_spec u)

/-- `message::DecodeError::clone` -/
theorem decodeerror_clone_refines (x : message.DecodeError) :
    ∃ r, message.DecodeError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ L : Proto.Bytes, offScan L (.Err r) = offScan L (.Err x)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodeerror_clone_spec x)
  exact ⟨r, h, hr, fun L => by rw [hr]⟩

/-- `message::skip_error`: a skipping failure keeps its kind; neither kind is a spec remainder. -/
theorem skip_error_refines (e : skip.GroupStackLimit) :
    ∃ r, message.skip_error e = ok r ∧ ((r = .Malformed ∨ r = .GroupDepthExceeded) ∧
      ∀ (L p : Proto.Bytes), offScan L (.Err r) = scanResult L (.Err e) ∧
        scanResult L (.Err e) ≠ some (.remainder p)) :=
  ok_of_spec (skip_error_spec e)

/-- `message::skip_unknown`: the GD-1 `skipFieldValue` of the body at `start`, which is the pinned
`Proto.skipFieldValue` unless a 65th group would open. -/
theorem skip_unknown_refines (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    ∃ r, message.skip_unknown field wt bs start = ok r ∧
      (offScan (absBytes bs) r = GD1.skipFieldValue field.val wt.val ((absBytes bs).drop start.val) ∧
      (if wt.val = 3 ∧ GD1.fits ((absBytes bs).drop start.val).length [field.val]
          ((absBytes bs).drop start.val) = false
       then r = .Err .GroupDepthExceeded
       else offScan (absBytes bs) r =
         (Proto.skipFieldValue field.val wt.val ((absBytes bs).drop start.val)).map GD1.Scan.remainder) ∧
      r ≠ .Err .OutOfRange ∧ ∀ p, r = .Ok p → start.val ≤ p.val ∧ p.val ≤ bs.length) := by
  obtain ⟨r, h, hs1, hne, hb⟩ := ok_of_spec (skip_unknown_spec field wt bs start hs)
  refine ⟨r, h, hs1, ?_, hne, hb⟩
  rw [GD1.skipFieldValue_eq] at hs1
  split
  · rename_i hd
    rw [ite_eq_left hd] at hs1
    cases r with
    | Ok p => simp [offScan] at hs1
    | Err e => cases e <;> simp_all [offScan, errScan]
  · rename_i hd
    rwa [ite_eq_right hd] at hs1

/-- `uuid::MSB_KEY`: the first byte of `Proto.uuid` whenever `msb` is nonzero. -/
theorem msb_key_refines :
    ∃ k, uuid.MSB_KEY = k ∧ ∀ id : UUID, id.msb.val ≠ 0 → (Proto.uuid id).head? = some (toByte k) :=
  ⟨_, rfl, fun id h => by simp [msb_key_eq, Proto.uuid, Proto.word, h]⟩

/-- `uuid::LSB_KEY`: the first byte of `Proto.uuid` when only `lsb` is nonzero. -/
theorem lsb_key_refines :
    ∃ k, uuid.LSB_KEY = k ∧ ∀ id : UUID, id.msb.val = 0 → id.lsb.val ≠ 0 →
      (Proto.uuid id).head? = some (toByte k) :=
  ⟨_, rfl, fun id h0 h => by simp [lsb_key_eq, Proto.uuid, Proto.word, h0, h]⟩

/-- `uuid::fixed64_field`: one nonzero `Proto.word`: the key, then `Proto.little 8` of the word. -/
theorem fixed64_field_refines (key : U8) (word : U64) :
    ∃ a, uuid.fixed64_field key word = ok a ∧ (a.val.map toByte = toByte key :: little 8 word.val ∧
      (word.val ≠ 0 → ∀ (w : Fin (2 ^ 64)), w.val = word.val → a.val.map toByte = Proto.word (toByte key) w)) := by
  obtain ⟨a, h, ha⟩ := ok_of_spec (fixed64_field_spec key word)
  refine ⟨a, h, ha, fun hw w hv => ?_⟩
  rw [word_nonzero _ _ (by omega), ha, hv]

/-- `uuid::uuid_message`: `Proto.uuid`, 0, 9 or 18 bytes (so at most 18), then a zero tail. -/
theorem uuid_message_refines (id : up_core.uuid.UUID) :
    ∃ r, uuid.uuid_message id = ok r ∧
      ((r.1.val.take r.2.val).map toByte = Proto.uuid (absUuid id) ∧
      (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      (r.2.val = 0 ∨ r.2.val = 9 ∨ r.2.val = 18) ∧ r.2.val ≤ 18 ∧
      r.2.val = (Proto.uuid (absUuid id)).length) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := ok_of_spec (uuid_message_spec id)
  exact ⟨r, h, h1, h2, h3, by omega, h4⟩

/-- `uuid::MAX_UUID_LEN`: no `Proto.uuid` encoding is longer, and one is exactly this long. -/
theorem max_uuid_len_refines :
    ∃ m, uuid.MAX_UUID_LEN = m ∧ (∀ id : UUID, (Proto.uuid id).length ≤ m.val) ∧
      ∃ id : UUID, (Proto.uuid id).length = m.val := by
  have hm : uuid.MAX_UUID_LEN.val = 18 := by unfold uuid.MAX_UUID_LEN; rfl
  refine ⟨_, rfl, fun id => ?_, ⟨1, 1⟩, by rw [hm]; decide⟩
  have hw : ∀ (k : UInt8) (w : Fin (2 ^ 64)), (Proto.word k w).length ≤ 9 := by
    intro k w
    by_cases h : w.val = 0
    · rw [word_zero k w h]; simp
    · rw [word_nonzero k w h]; simp [little_length]
  have h1 := hw 9 id.msb; have h2 := hw 17 id.lsb
  rw [hm]
  simp only [Proto.uuid, List.length_append]
  omega

/-- `uuid::encode_uuid`: `Proto.uuid` at the start of `out` with every other byte kept, or
`OutputTooSmall` with `out` unchanged exactly when it does not fit. -/
theorem encode_uuid_refines (id : up_core.uuid.UUID) (out : Slice U8) :
    ∃ r, uuid.encode_uuid id out = ok r ∧
      (match r with
       | (.Ok n, out') => n.val = (Proto.uuid (absUuid id)).length ∧
           (Proto.uuid (absUuid id)).length ≤ out.length ∧ out'.length = out.length ∧
           Splice out out' 0 (Proto.uuid (absUuid id))
       | (.Err e, out') => e = .OutputTooSmall ∧ out' = out ∧
           out.length < (Proto.uuid (absUuid id)).length) := by
  obtain ⟨⟨r, out'⟩, h, hr⟩ := ok_of_spec (encode_uuid_spec id out)
  refine ⟨_, h, ?_⟩
  cases r <;> exact hr

/-- `uuid::read_word`: on wire type 1, the pinned `Proto.takeWord 8` of the body at `start`. -/
theorem read_word_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ o, uuid.read_word wt bs start = ok o ∧
      (o.map (fun w => (w.val, (absBytes bs).drop (start.val + 8))) =
        (if wt.val = 1 then takeWord 8 ((absBytes bs).drop start.val) else none) ∧
      ∀ w ∈ o, start.val + 8 ≤ bs.length) :=
  ok_of_spec (read_word_spec wt bs start hs)

/-- `uuid::decode_uuid`: `GD1.uuid?`, the pinned `Proto.uuid?` under the GD-1 bound. A decoded
`UUID` is the frozen value, a malformed refusal is a frozen refusal, the only other refusal is the
GD-1 depth refusal, and `OutOfRange` never occurs. -/
theorem decode_uuid_refines (bs : Slice U8) :
    ∃ r, uuid.decode_uuid bs = ok r ∧
      (uuidRes r = GD1.uuid? (absBytes bs) ∧ r ≠ .Err .OutOfRange ∧
      (∀ u, r = .Ok u → Proto.uuid? (absBytes bs) = some (absUuid u)) ∧
      (r = .Err .Malformed → Proto.uuid? (absBytes bs) = none)) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (decode_uuid_spec bs)
  exact ⟨r, h, h1, h2, (uuidRes_frozen _ r h1).1, (uuidRes_frozen _ r h1).2⟩

/-! ## C3: `message.rs` field helpers and the `UStatus` codec -/

/-- `message::read_block`: on wire type 2, the pinned `Proto.readBlock` of the body at `start`,
as an absolute range. -/
theorem read_block_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, message.read_block wt bs start = ok r ∧
      (blockOut bs r = (if wt.val = 2 then Messages.need (readBlock ((absBytes bs).drop start.val))
          else .error .malformed) ∧
      ∀ f t, r = .Ok (f, t) → start.val < f.val ∧ f.val ≤ t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_block_spec wt bs start hs)
  exact ⟨r, h, by rw [h1]; rfl, h2⟩

/-- `message::byte_span`: `bytes[first..stop]`, or `none` for an invalid range. -/
theorem byte_span_refines (bs : Slice U8) (f t : Usize) :
    ∃ o, message.byte_span bs f t = ok o ∧
      (o.map absBytes = (if f.val ≤ t.val ∧ t.val ≤ bs.length then some (absRange bs f.val t.val) else none) ∧
      ∀ L : Proto.Bytes, L = absBytes bs → ∀ x ∈ o, absBytes x = (L.drop f.val).take (t.val - f.val)) := by
  obtain ⟨o, h, ho⟩ := ok_of_spec (byte_span_spec bs f t)
  refine ⟨o, h, ho, fun L hL x hx => ?_⟩
  subst hL; rw [hx] at ho
  split at ho
  · simp only [Option.map_some, Option.some.injEq] at ho; rw [ho]; rfl
  · simp at ho

/-- `message::is_utf8_continuation`: `10xxxxxx`; a lone continuation byte is not a `Proto.string?`. -/
theorem is_utf8_continuation_refines (b : U8) :
    ∃ r, message.is_utf8_continuation b = ok r ∧ (r = (toUInt8 b).isUTF8ContinuationByte ∧
      (r = true → Proto.string? [toUInt8 b] = none)) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (is_utf8_continuation_spec b)
  have key : ∀ x : UInt8, x.isUTF8ContinuationByte = true → Proto.string? [x] = none := by
    decide +kernel
  exact ⟨r, h, hr, fun ht => key _ (by rw [← hr]; exact ht)⟩

/-- `message::is_valid_utf8_range`: strict UTF-8 of `bytes[start..stop]`, as the pinned
`Proto.string?` decides it. -/
theorem is_valid_utf8_range_refines (bs : Slice U8) (f t : Usize) :
    ∃ r, message.is_valid_utf8_range bs f t = ok r ∧
      (r = (decide (f.val ≤ t.val ∧ t.val ≤ bs.length) && (Proto.string? (absRange bs f.val t.val)).isSome)) := by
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

/-- `message::put_byte`: one byte at `offset`, or `none` past the end. -/
theorem put_byte_refines (out : Slice U8) (offset : Usize) (b : U8) :
    ∃ r, message.put_byte out offset b = ok r ∧
      (Wrote out offset.val [UInt8.ofNat b.val] r ∧
      ∀ c : Proto.Bytes, c = [UInt8.ofNat b.val] → Wrote out offset.val c r) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_byte_spec out offset b)
  exact ⟨r, h, hr, fun c hc => hc ▸ hr⟩

/-- `message::put_bytes`: `source` at `offset`, one byte at a time, or `none` when it does not fit. -/
theorem put_bytes_refines (out : Slice U8) (offset : Usize) (src : Slice U8) (hoff : offset.val ≤ out.length) :
    ∃ r, message.put_bytes out offset src = ok r ∧
      (Wrote out offset.val (absBytes src) r ∧
      ∀ c : Proto.Bytes, c = absBytes src → Wrote out offset.val c r) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_bytes_spec out offset src hoff)
  exact ⟨r, h, hr, fun c hc => hc ▸ hr⟩

/-- `message::put_varint`: the minimal `Proto.varint 10` at `offset`. -/
theorem put_varint_refines (out : Slice U8) (offset : Usize) (v : U64) (hoff : offset.val ≤ out.length) :
    ∃ r, message.put_varint out offset v = ok r ∧ Wrote out offset.val (varint 10 v.val) r :=
  ok_of_spec (put_varint_spec out offset v hoff)

/-- `message::put_block`: the key, the length and the body, which is the pinned `Proto.block` for
a length below `2^31` (`none` otherwise). -/
theorem put_block_refines (out : Slice U8) (offset : Usize) (key : U8) (src : Slice U8) :
    ∃ r, message.put_block out offset key src = ok r ∧
      (Emit (decide (src.length < 2 ^ 31)) out offset.val
        (UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src) r ∧
      (src.length < 2 ^ 31 → UInt8.ofNat key.val :: varint 10 src.length ++ absBytes src =
        Proto.block (UInt8.ofNat key.val) (absBytes src))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (put_block_spec out offset key src)
  refine ⟨r, h, hr, fun hl => ?_⟩
  have := block_eq key.val (absBytes src) (by rw [absBytes_length]; exact hl)
  rw [absBytes_length] at this; exact this

/-- `message::EncodeError::clone` -/
theorem encodeerror_clone_refines (x : message.EncodeError) :
    ∃ r, message.EncodeError.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (s : Proto.UStatus) (out : Slice U8), AtomicOut s out (.Err r, out) ↔ AtomicOut s out (.Err x, out)) := by
  have h : message.EncodeError.Insts.CoreCloneClone.clone x = ok x := by
    simp [message.EncodeError.Insts.CoreCloneClone.clone]
  exact ⟨x, h, rfl, fun _ _ => Iff.rfl⟩

/-- `message::block_len`: the length of the pinned `Proto.block`, or `none` exactly for a length of
`2^31` or more. -/
theorem block_len_refines (src : Slice U8) :
    ∃ r, message.block_len src = ok r ∧
      (match r with
       | none => 2 ^ 31 ≤ src.length
       | some n => src.length < 2 ^ 31 ∧ ∀ key : UInt8, n.val = (Proto.block key (absBytes src)).length) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (block_len_spec src)
  refine ⟨r, h, ?_⟩
  cases r with
  | none => exact hr
  | some n =>
    obtain ⟨h31, hn⟩ := hr
    refine ⟨h31, fun key => ?_⟩
    rw [varint_ten_eq_five _ (by omega)] at hn
    simp only [Proto.block, List.length_append, List.length_cons, absBytes_length, hn]; omega

/-- `status::StatusFields::clone` -/
theorem statusfields_clone_refines (x : status.StatusFields) :
    ∃ r, status.StatusFields.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ (bs : Slice U8) (s : Proto.UStatus), StatusRel bs r s ↔ StatusRel bs x s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (statusfields_clone_spec x)
  exact ⟨r, h, hr, fun bs s => by rw [hr]⟩

/-- `status::DecodedStatus::clone` -/
theorem decodedstatus_clone_refines (x : status.DecodedStatus) :
    ∃ r, status.DecodedStatus.Insts.CoreCloneClone.clone x = ok r ∧ (r = x ∧
      ∀ s : Proto.UStatus, ViewRel r s ↔ ViewRel x s) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decodedstatus_clone_spec x)
  exact ⟨r, h, hr, fun s => by rw [hr]⟩

/-- `status::DecodedStatus::code`: the up-core `UStatusCode` of the decoded `Proto.UStatus.code`. -/
theorem decodedstatus_code_refines (v : status.DecodedStatus) (s : Proto.UStatus) (h : ViewRel v s) :
    ∃ c, status.DecodedStatus.impl.code v = ok c ∧ absCode c = s.code :=
  ok_of_spec (view_code_spec v s h)

/-- `status::DecodedStatus::message_bytes`: the UTF-8 bytes of the decoded `Proto.UStatus.message`,
absent exactly when it is. These bytes always decode as strict UTF-8, so the Rust `message`
(`core::str::from_utf8` of them) never loses a message. -/
theorem decodedstatus_message_bytes_refines (v : status.DecodedStatus) (s : Proto.UStatus)
    (h : ViewRel v s) :
    ∃ o, status.DecodedStatus.impl.message_bytes v = ok o ∧
      (o.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
      ∀ m ∈ o, Proto.string? (absBytes m) = s.message) := by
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

/-- `status::DecodedStatus::detail_count`: the number of decoded `Proto.UStatus.details`. -/
theorem decodedstatus_detail_count_refines (v : status.DecodedStatus) (s : Proto.UStatus)
    (h : ViewRel v s) :
    ∃ n, status.DecodedStatus.impl.detail_count v = ok n ∧ n.val = s.details.length :=
  ok_of_spec (view_detail_count_spec v s h)

/-- `status::DecodedStatus::details`: a cursor before the first of `Proto.UStatus.details`, with all
of them remaining. -/
theorem decodedstatus_details_refines (v : status.DecodedStatus) (s : Proto.UStatus) (h : ViewRel v s) :
    ∃ d, status.DecodedStatus.impl.details v = ok d ∧ (d.input = v.input ∧
      CursorRel d.input s 0 d.offset.val ∧ d.remaining.val = s.details.length) :=
  ok_of_spec (view_details_spec v s h)

/-- `status::find_detail`: the range of the entry of `Proto.UStatus.details` at index `k`, or `none`
exactly when the cursor has passed all of them. -/
theorem find_detail_refines (bs : Slice U8) (offset : Usize) (s : Proto.UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    ∃ r, status.find_detail bs offset = ok r ∧
      (match r with
       | none => k = s.details.length
       | some (f, t) => f.val ≤ t.val ∧ t.val ≤ bs.length ∧ offset.val < t.val ∧
           s.details[k]? = some (absRange bs f.val t.val) ∧ CursorRel bs s (k + 1) t.val) :=
  ok_of_spec (find_detail_spec bs offset s k h)

/-- `status::next_detail`: the entry of `Proto.UStatus.details` at index `k` and the cursor after it,
or `none` exactly when the cursor has passed all of them. -/
theorem next_detail_refines (bs : Slice U8) (offset : Usize) (s : Proto.UStatus) (k : Nat)
    (h : CursorRel bs s k offset.val) :
    ∃ r, status.next_detail bs offset = ok r ∧
      (match r with
       | none => k = s.details.length
       | some (d, t) => s.details[k]? = some (absBytes d) ∧ offset.val < t.val ∧
           CursorRel bs s (k + 1) t.val) :=
  ok_of_spec (next_detail_spec bs offset s k h)

/-- `status::signed_code`: the pinned `Proto.int32?`. -/
theorem signed_code_refines (v : U64) :
    ∃ r, status.signed_code v = ok r ∧ r.map absI32 = Proto.int32? v.val :=
  ok_of_spec (signed_code_spec v)

/-- `status::read_any_field`: one field of a `google.protobuf.Any` (`Proto.anyEnvelope` step). -/
theorem read_any_field_refines (field : U32) (wt : U8) (bs : Slice U8) (start : Usize)
    (hs : start.val ≤ bs.length) :
    ∃ r, status.read_any_field field wt bs start = ok r ∧
      ((∀ L : Proto.Bytes, L = absBytes bs → endOut bs r = anyStep field.val wt.val (L.drop start.val)) ∧
      ∀ t, r = .Ok t → start.val ≤ t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_any_field_spec field wt bs start hs)
  exact ⟨r, h, fun L hL => hL ▸ h1, h2⟩

/-- `status::check_any`: `anyValidGD`, which agrees with the pinned `Proto.anyValid`. -/
theorem check_any_refines (bs : Slice U8) :
    ∃ r, status.check_any bs = ok r ∧ (unitOut r = anyValidGD (absBytes bs) ∧
      Agrees (unitOut r) (guard (Proto.anyValid (absBytes bs) = true))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (check_any_spec bs)
  exact ⟨r, h, hr, by rw [hr]; exact Messages.anyValidGD_agrees _⟩

/-- `status::read_code`: wire type 0, a `Proto.readU64` varint and a `Proto.int32?` code. -/
theorem read_code_refines (wt : U8) (bs : Slice U8) (start : Usize) (hs : start.val ≤ bs.length) :
    ∃ r, status.read_code wt bs start = ok r ∧
      ((∀ L : Proto.Bytes, L = absBytes bs → codeOut bs r = codeStep wt.val (L.drop start.val)) ∧
      ∀ c t, r = .Ok (c, t) → start.val < t.val ∧ t.val ≤ bs.length) := by
  obtain ⟨r, h, h1, h2⟩ := ok_of_spec (read_code_spec wt bs start hs)
  exact ⟨r, h, fun L hL => hL ▸ h1, h2⟩

/-- `status::read_detail`: one detail field, a GD-1 `Proto.anyValid` envelope appended to
`Proto.UStatus.details`. -/
theorem read_detail_refines (seen : status.StatusFields) (wt : U8) (bs : Slice U8)
    (start : Usize) (s : Proto.UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    ∃ r, status.read_detail seen wt bs start = ok r ∧
      StatusStepOut bs start.val r
        (do let (dbs, after) ← blockStep wt.val ((absBytes bs).drop start.val)
            anyValidGD dbs
            pure ({ s with details := s.details ++ [dbs] }, after)) :=
  ok_of_spec (read_detail_spec seen wt bs start s hs hrel hc)

/-- `status::read_status_field`: one `Proto.readStatus` field step under GD-1. -/
theorem read_status_field_refines (seen : status.StatusFields) (field : U32)
    (wt : U8) (bs : Slice U8) (start : Usize) (s : Proto.UStatus) (hs : start.val ≤ bs.length)
    (hrel : StatusRel bs seen s) (hc : seen.detail_total.val < start.val) :
    ∃ r, status.read_status_field seen field wt bs start = ok r ∧
      StatusStepOut bs start.val r (statusStep s field.val wt.val ((absBytes bs).drop start.val)) :=
  ok_of_spec (read_status_field_spec seen field wt bs start s hs hrel hc)

/-- `status::read_fields`: the fields of `statusGD`, which agrees with the pinned `Proto.status?`. -/
theorem read_fields_refines (bs : Slice U8) :
    ∃ r, status.read_fields bs = ok r ∧
      (FieldsOut bs r (statusGD (absBytes bs)) ∧
      Agrees (statusGD (absBytes bs)) (Proto.status? (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (read_fields_spec bs)
  exact ⟨r, h, hr, Messages.statusGD_agrees _⟩

/-- `status::decode_status`: `statusGD`, which agrees with the pinned `Proto.status?`: a decoded view
holds the input and represents the frozen status, and every refusal other than the GD-1 depth
refusal is a frozen refusal. -/
theorem decode_status_refines (bs : Slice U8) :
    ∃ r, status.decode_status bs = ok r ∧
      (StatusOut bs r (statusGD (absBytes bs)) ∧
      Agrees (statusGD (absBytes bs)) (Proto.status? (absBytes bs))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (decode_status_spec bs)
  exact ⟨r, h, hr, Messages.statusGD_agrees _⟩

/-- For a representable message, the code and message chunks are `Proto.status` without details. -/
theorem head_status (c : Int32) (t : Option String)
    (hv : textValid (t.map (fun s => s.toUTF8.toList)) = true) :
    codeChunk c ++ textChunk (t.map (fun s => s.toUTF8.toList)) =
      Proto.status { code := c, message := t } := by
  have h := status_chunks c t []
  rw [hv] at h
  simp only [List.all_nil, Bool.and_self, ↓reduceIte, List.flatMap_nil, List.append_nil] at h
  unfold writeStatusGD at h
  split at h
  · simpa using h.symm
  · cases h

/-- A message of `2^31` bytes or more is not representable, whatever the details. -/
theorem long_message (c : Int32) (t : Option String) (ds : List Proto.Bytes)
    (hv : textValid (t.map (fun s => s.toUTF8.toList)) = false) :
    Proto.writeStatus? { code := c, message := t, details := ds } = none := by
  cases t with
  | none => simp [textValid] at hv
  | some s =>
    have hsz : s.toUTF8.toList.length = s.toUTF8.size := by
      rw [byteArray_toList_eq_data, Array.length_toList]; rfl
    simp only [Option.map_some, textValid, hsz] at hv
    unfold Proto.writeStatus? Proto.statusRepresentable
    simp only [Option.all_some, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `status::head_len`: the length of `Proto.status` without details, or `MessageTooLong` exactly when
`Proto.writeStatus?` refuses the message. `t` is the message whose UTF-8 bytes are passed. -/
theorem head_len_refines (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (t : Option String) (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList)) :
    ∃ r, status.head_len code text = ok r ∧
      (match r with
       | .Ok n => n.val = (Proto.status { code := absCode code, message := t }).length
       | .Err e => e = .MessageTooLong ∧ ∀ ds : List Proto.Bytes,
           Proto.writeStatus? { code := absCode code, message := t, details := ds } = none) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (head_len_spec code text)
  refine ⟨r, h, ?_⟩
  rw [ht] at hr
  cases r with
  | Ok n => exact by rw [← head_status _ _ hr.1]; exact hr.2
  | Err e => exact ⟨hr.1, fun ds => long_message _ _ ds hr.2⟩

/-- A valid GD-1 detail is a valid `Proto.anyValid` envelope and its chunk is `Proto.block 26`. -/
theorem detail_block (d : Proto.Bytes) (hv : detailValid d = true) :
    Proto.anyValid d = true ∧ detailChunk d = Proto.block 26 d := by
  refine ⟨?_, by simpa using details_eq [d] (by simp [hv])⟩
  simp only [detailValid, Bool.and_eq_true] at hv
  apply Messages.anyValidGD_ok
  obtain ⟨h1, _⟩ := hv
  revert h1; cases anyValidGD d <;> simp [Messages.succeeded]

/-- `status::detail_len`: `total` plus the length of the `Proto.block 26` field of a `Proto.anyValid`
envelope. Every refusal names its cause and position. -/
theorem detail_len_refines (detail : Slice U8) (index total : Usize) :
    ∃ r, status.detail_len detail index total = ok r ∧
      (match r with
       | .Ok n => Proto.anyValid (absBytes detail) = true ∧
           n.val = total.val + (Proto.block 26 (absBytes detail)).length
       | .Err .OutputTooSmall => Proto.anyValid (absBytes detail) = true ∧
           Usize.max < total.val + (Proto.block 26 (absBytes detail)).length
       | .Err .MessageTooLong => False
       | .Err (.DetailTooLong i) => i = index ∧ 2 ^ 31 ≤ detail.length
       | .Err (.InvalidDetail i e) => i = index ∧
           anyValidGD (absBytes detail) = .error (absErr e) ∧
           (e ≠ .GroupDepthExceeded → Proto.anyValid (absBytes detail) = false)) := by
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
      cases hv : Proto.anyValid (absBytes detail)
      · rfl
      · simp [hv, guard] at hf

/-- `status::write_head`: `Proto.status` without details at the start of `out`, written exactly when
the message is representable and it fits. -/
theorem write_head_refines (code : up_core.status.UStatusCode) (text : Option (Slice U8))
    (out : Slice U8) :
    ∃ r, status.write_head code text out = ok r ∧
      (Emit (textValid (text.map absBytes)) out 0
        (codeChunk (absCode code) ++ textChunk (text.map absBytes)) r ∧
      ∀ t : Option String, text.map absBytes = t.map (fun s => s.toUTF8.toList) →
        textValid (text.map absBytes) = true →
        codeChunk (absCode code) ++ textChunk (text.map absBytes) =
          Proto.status { code := absCode code, message := t }) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (write_head_spec code text out)
  refine ⟨r, h, hr, fun t ht hv => ?_⟩
  rw [ht] at hv ⊢; exact head_status _ _ hv

/-- `status::write_detail`: one `Proto.block 26` detail field at `offset`, written exactly when its
length is below `2^31` and it fits. -/
theorem write_detail_refines (detail out : Slice U8) (offset : Usize) :
    ∃ r, status.write_detail detail out offset = ok r ∧
      (Emit (decide (detail.length < 2 ^ 31)) out offset.val (detailChunk (absBytes detail)) r ∧
      (detail.length < 2 ^ 31 → detailChunk (absBytes detail) = Proto.block 26 (absBytes detail))) := by
  obtain ⟨r, h, hr⟩ := ok_of_spec (write_detail_spec detail out offset)
  exact ⟨r, h, hr, fun hl => block_eq 26 (absBytes detail) (by rw [absBytes_length]; exact hl)⟩

end UpWireProtobufCore.Headline
