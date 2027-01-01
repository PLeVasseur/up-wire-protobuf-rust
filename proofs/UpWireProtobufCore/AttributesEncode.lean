-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.UpCoreAttributes

/-!
# `UAttributes` and `UMessage` protobuf encoding, views, and equality (`attributes.rs`)

Refines `encode_uattributes`, `encode_umessage`, `uri::write_uuri_at`, `message::block_len_for`,
all wire-key constants, `DecodedAttributes` / `DecodedMessage` accessors, and field-wise
equality directly against live `UPProtocol.Spec.Wires.Protobuf.{uattributes, writeAttributes?,
umessage, writeMessage?}` (`up-spec-lean4` `v0.12.1`).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf

namespace UpWireProtobufCore

/-! ## Shared helpers (`block_len_for`, `write_uuri_at`, wire key constants) -/

theorem block_len_for_spec (body_len : Usize) :
    message.block_len_for body_len ⦃ o =>
      match o with
      | none => 2 ^ 31 ≤ body_len.val
      | some n => body_len.val < 2 ^ 31 ∧
          n.val = 1 + (varint 5 body_len.val).length + body_len.val ∧
          ∀ (key : UInt8) (bs : Bytes), bs.length = body_len.val →
            n.val = (Protobuf.block key bs).length ⦄ := by
  unfold message.block_len_for
  step with representable_len_u64_spec body_len as ⟨o, ho⟩
  by_cases h31 : body_len.val < 2 ^ 31
  · simp only [h31, ↓reduceIte] at ho
    cases o with
    | none => simp at ho
    | some len64 =>
      simp only [Option.map_some, Option.some.injEq] at ho
      step with write_varint_spec len64 as ⟨arr, header, _, _, _, hh10, hhlen⟩
      have hv5 : varint 10 len64.val = varint 5 body_len.val := by
        rw [ho]; exact varint_ten_eq_five body_len.val (by omega)
      have hw1 : (core.num.Usize.wrapping_add body_len header).val = body_len.val + header.val :=
        usize_wadd_small body_len header (by omega)
      have hw2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add body_len header) 1#usize).val =
          body_len.val + header.val + 1 := by
        rw [usize_wadd_small _ 1#usize (by rw [hw1]; simp; omega), hw1]; simp
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨h31, by rw [hw2, hhlen, hv5]; omega, fun key bs hbs => ?_⟩
      simp only [Protobuf.block, List.length_append, List.length_cons, hbs, hw2, hhlen, hv5]
      omega
  · simp only [h31, ↓reduceIte] at ho
    cases o with
    | some _ => simp at ho
    | none => simp only [WP.spec_ok]; omega

private theorem emit_off_le_at {out out1 : Slice U8} {initial off : Usize} {c : Bytes}
    (he : Emit true out initial.val c (some off, out1)) : off.val ≤ out1.length := by
  obtain ⟨hl, he⟩ := he
  dsimp only at hl he
  by_cases hf : initial.val + c.length ≤ out.length
  · rw [ite_eq_left ⟨rfl, hf⟩] at he
    obtain ⟨⟨n, hn, hnv⟩, _⟩ := he
    simp only [Option.some.injEq] at hn; subst hn; omega
  · rw [ite_eq_right (fun h' => hf h'.2)] at he; cases he

private theorem empty_auth_iff (s : UUri) :
    s.authorityName.toUTF8.toList.length = 0 ↔ s.authorityName = "" := by
  constructor
  · intro h
    have hnil : s.authorityName.toUTF8.toList = [] := List.eq_nil_of_length_eq_zero h
    have hf := fromUTF8?_toUTF8_toList s.authorityName
    rw [hnil] at hf
    have he : String.fromUTF8? (toByteArray []) = some "" := by decide
    rw [he] at hf
    exact (Option.some.inj hf).symm
  · intro h
    rw [h, byteArray_toList_eq_data]
    decide

theorem write_uuri_at_spec (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s)
    (out : Slice U8) (initial : Usize) (hinit : initial.val ≤ out.length) :
    uri.write_uuri_at u out initial ⦃ r => Emit true out initial.val (Protobuf.uri s) r ⦄ := by
  unfold uri.write_uuri_at
  step with uuri_authority_bytes_spec u s h as ⟨host, hhost_bytes, hhost_len⟩
  have write_scalars : ∀ (out0 : Slice U8) (off0 : Usize) (prefix_bytes : Bytes)
      (he0 : Emit true out initial.val prefix_bytes (some off0, out0)),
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
        Emit true out initial.val
          (prefix_bytes ++ Protobuf.scalar 16 s.typeId.val ++ Protobuf.scalar 24 s.instanceId.val ++
            Protobuf.scalar 32 s.major.val ++ Protobuf.scalar 40 s.resourceId.val) r ⦄ := by
    intro out0 off0 prefix_bytes he0
    step with uuri_type_id_spec u s h as ⟨t16, ht16⟩
    simp only [lift, bind_ok]
    have ht64 : (core.convert.num.FromU64U16.from t16).val = s.typeId.val := by
      rw [core.convert.num.FromU64U16.from_val_eq, ht16]
    have hps1 := put_scalar_spec out0 off0 uri.TYPE_ID_KEY (core.convert.num.FromU64U16.from t16)
      (emit_off_le_at he0) (by have := s.typeId.isLt; omega)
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
        (emit_off_le_at he1) (by have := s.instanceId.isLt; omega)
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
          (emit_off_le_at he2) (by have := s.major.isLt; omega)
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
            (emit_off_le_at he3) (by have := s.resourceId.isLt; omega)
          rw [hr64, resource_id_key_eq] at hps4
          rw [resource_id_key_eq]
          apply WP.spec_mono hps4
          intro r4 hr4
          simpa [List.append_assoc] using emit_seq he3 (emit_of_wrote hr4)
  simp only [core.slice.Slice.is_empty, bind_ok]
  unfold Protobuf.uri
  by_cases hempty : host.length = 0
  · have hauth0 : s.authorityName = "" :=
      (empty_auth_iff s).mp (by rw [← hhost_bytes, absBytes_length]; exact hempty)
    simp only [hempty, decide_true, ↓reduceIte, hauth0]
    exact write_scalars out initial [] (emit_empty out initial hinit)
  · have hauthne : s.authorityName ≠ "" := fun he =>
      hempty (by rw [← absBytes_length, hhost_bytes]; exact (empty_auth_iff s).mpr he)
    simp only [hempty, decide_false, Bool.false_eq_true, ↓reduceIte, hauthne]
    step with put_block_spec out initial uri.AUTHORITY_KEY host as ⟨o0, out0, hr0⟩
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

theorem attr_id_key_eq : attributes.ATTR_ID_KEY = 10#u8 := by unfold attributes.ATTR_ID_KEY; rfl
theorem attr_type_key_eq : attributes.ATTR_TYPE_KEY = 16#u8 := by unfold attributes.ATTR_TYPE_KEY; rfl
theorem attr_source_key_eq : attributes.ATTR_SOURCE_KEY = 26#u8 := by unfold attributes.ATTR_SOURCE_KEY; rfl
theorem attr_sink_key_eq : attributes.ATTR_SINK_KEY = 34#u8 := by unfold attributes.ATTR_SINK_KEY; rfl
theorem attr_priority_key_eq : attributes.ATTR_PRIORITY_KEY = 40#u8 := by unfold attributes.ATTR_PRIORITY_KEY; rfl
theorem attr_ttl_key_eq : attributes.ATTR_TTL_KEY = 48#u8 := by unfold attributes.ATTR_TTL_KEY; rfl
theorem attr_permission_level_key_eq : attributes.ATTR_PERMISSION_LEVEL_KEY = 56#u8 := by
  unfold attributes.ATTR_PERMISSION_LEVEL_KEY; rfl
theorem attr_commstatus_key_eq : attributes.ATTR_COMMSTATUS_KEY = 64#u8 := by
  unfold attributes.ATTR_COMMSTATUS_KEY; rfl
theorem attr_reqid_key_eq : attributes.ATTR_REQID_KEY = 74#u8 := by unfold attributes.ATTR_REQID_KEY; rfl
theorem attr_token_key_eq : attributes.ATTR_TOKEN_KEY = 82#u8 := by unfold attributes.ATTR_TOKEN_KEY; rfl
theorem attr_traceparent_key_eq : attributes.ATTR_TRACEPARENT_KEY = 90#u8 := by
  unfold attributes.ATTR_TRACEPARENT_KEY; rfl
theorem attr_encoding_key_eq : attributes.ATTR_ENCODING_KEY = 96#u8 := by
  unfold attributes.ATTR_ENCODING_KEY; rfl
theorem msg_attributes_key_eq : attributes.MSG_ATTRIBUTES_KEY = 10#u8 := by
  unfold attributes.MSG_ATTRIBUTES_KEY; rfl
theorem msg_payload_key_eq : attributes.MSG_PAYLOAD_KEY = 18#u8 := by
  unfold attributes.MSG_PAYLOAD_KEY; rfl
theorem encoding_limit_eq : attributes.ENCODING_LIMIT = 65536#u32 := by
  unfold attributes.ENCODING_LIMIT; rfl

/-! ## `DecodedAttributes` / `DecodedMessage` relations, accessors, and equality -/

/-- Refinement relation between a Rust `DecodedAttributes` and a spec
`UPProtocol.Wires.Protobuf.DecodedAttributes`. -/
structure DecodedAttributesRel (r : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) : Prop where
  id : r.id.map absUuid = a.id
  kind_raw : absI32 r.kind_raw = a.kind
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

/-- Refinement relation between a Rust `DecodedMessage` and a spec
`UPProtocol.Wires.Protobuf.WireMessage`. -/
structure DecodedMessageRel (r : attributes.DecodedMessage)
    (m : UPProtocol.Wires.Protobuf.WireMessage) : Prop where
  attributes : DecodedAttributesRel r.attributes m.attributes
  payload : r.payload.map absBytes = m.payload

theorem decoded_attributes_id_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.id d ⦃ o => o = d.id ∧ o.map absUuid = a.id ⦄ := by
  simp [attributes.DecodedAttributes.impl.id, h.id]

theorem decoded_attributes_kind_raw_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.kind_raw d ⦃ k => k = d.kind_raw ∧ absI32 k = a.kind ⦄ := by
  simp [attributes.DecodedAttributes.impl.kind_raw, h.kind_raw]

theorem decoded_attributes_kind_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.kind d ⦃ r =>
      match r with
      | .Ok ok_k => UPProtocol.Basics.kind? a.kind = some (absOptKind ok_k)
      | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? a.kind = none ⦄ := by
  unfold attributes.DecodedAttributes.impl.kind
  rw [← h.kind_raw]
  exact umessagetype_from_i32_spec d.kind_raw

theorem decoded_attributes_source_spec (d : attributes.DecodedAttributes) :
    attributes.DecodedAttributes.impl.source d ⦃ o => o = d.source ⦄ := by
  unfold attributes.DecodedAttributes.impl.source
  cases d.source <;> simp

theorem decoded_attributes_sink_spec (d : attributes.DecodedAttributes) :
    attributes.DecodedAttributes.impl.sink d ⦃ o => o = d.sink ⦄ := by
  unfold attributes.DecodedAttributes.impl.sink
  cases d.sink <;> simp

theorem decoded_attributes_priority_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.priority d ⦃ p => p = d.priority ∧ absI32 p = a.priority ⦄ := by
  simp [attributes.DecodedAttributes.impl.priority, h.priority]

theorem decoded_attributes_ttl_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.ttl d ⦃ t => t = d.ttl ∧ t.val = a.ttl.val ⦄ := by
  simp [attributes.DecodedAttributes.impl.ttl, h.ttl]

theorem decoded_attributes_permission_level_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.permission_level d ⦃ p =>
      p = d.permission_level ∧ p.map (·.val) = a.permissionLevel.map (·.val) ⦄ := by
  simp [attributes.DecodedAttributes.impl.permission_level, h.permission_level]

theorem decoded_attributes_commstatus_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.commstatus d ⦃ c =>
      c = d.commstatus ∧ c.map absCode = a.commstatus ⦄ := by
  simp [attributes.DecodedAttributes.impl.commstatus, h.commstatus]

theorem decoded_attributes_request_id_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.request_id d ⦃ o =>
      o = d.request_id ∧ o.map absUuid = a.requestId ⦄ := by
  simp [attributes.DecodedAttributes.impl.request_id, h.request_id]

theorem decoded_attributes_token_bytes_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.token_bytes d ⦃ o =>
      o = d.token ∧ o.map absBytes = a.token.map (fun s => s.toUTF8.toList) ⦄ := by
  simp [attributes.DecodedAttributes.impl.token_bytes, h.token]

theorem decoded_attributes_token_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.token d ⦃ o =>
      o.map absBytes = a.token.map (fun s => s.toUTF8.toList) ⦄ := by
  unfold attributes.DecodedAttributes.impl.token
  step with decoded_attributes_token_bytes_spec d a h as ⟨ob, _, hob⟩
  cases ob with
  | none => simp only [WP.spec_ok]; exact hob
  | some utf8 =>
    cases hat : a.token with
    | none => rw [hat] at hob; simp at hob
    | some text =>
      rw [hat] at hob
      simp only [Option.map_some, Option.some.injEq] at hob
      simp only [core.str.converts.from_utf8]
      have hba : (⟨(utf8.val.map fun b => UInt8.ofNat b.val).toArray⟩ : ByteArray) =
          toByteArray text.toUTF8.toList := by
        change toByteArray (absBytes utf8) = toByteArray text.toUTF8.toList
        rw [hob]
      rw [hba, fromUTF8?_toUTF8_toList]
      simp only [bind_ok, WP.spec_ok]
      exact congrArg some hob

theorem decoded_attributes_traceparent_bytes_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.traceparent_bytes d ⦃ o =>
      o = d.traceparent ∧ o.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList) ⦄ := by
  simp [attributes.DecodedAttributes.impl.traceparent_bytes, h.traceparent]

theorem decoded_attributes_traceparent_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.traceparent d ⦃ o =>
      o.map absBytes = a.traceparent.map (fun s => s.toUTF8.toList) ⦄ := by
  unfold attributes.DecodedAttributes.impl.traceparent
  step with decoded_attributes_traceparent_bytes_spec d a h as ⟨ob, _, hob⟩
  cases ob with
  | none => simp only [WP.spec_ok]; exact hob
  | some utf8 =>
    cases hat : a.traceparent with
    | none => rw [hat] at hob; simp at hob
    | some text =>
      rw [hat] at hob
      simp only [Option.map_some, Option.some.injEq] at hob
      simp only [core.str.converts.from_utf8]
      have hba : (⟨(utf8.val.map fun b => UInt8.ofNat b.val).toArray⟩ : ByteArray) =
          toByteArray text.toUTF8.toList := by
        change toByteArray (absBytes utf8) = toByteArray text.toUTF8.toList
        rw [hob]
      rw [hba, fromUTF8?_toUTF8_toList]
      simp only [bind_ok, WP.spec_ok]
      exact congrArg some hob

theorem decoded_attributes_encoding_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.encoding d ⦃ o =>
      o = d.encoding ∧ o.map (·.val) = a.encoding.map (·.val) ⦄ := by
  simp [attributes.DecodedAttributes.impl.encoding, h.encoding]

private theorem descriptor_of_kind_some {k : Int32} {mk : UPProtocol.UMessageType}
    (h : UPProtocol.Basics.kind? k = some mk) : (UPProtocol.Basics.descriptor mk).1 = k := by
  unfold UPProtocol.Basics.kind? at h
  split at h
  · cases Option.some.inj h; rename_i h0; subst h0; rfl
  · split at h
    · cases Option.some.inj h; rename_i h1; subst h1; rfl
    · split at h
      · cases Option.some.inj h; rename_i h2; subst h2; rfl
      · split at h
        · cases Option.some.inj h; rename_i h3; subst h3; rfl
        · split at h
          · cases Option.some.inj h; rename_i h4; subst h4; rfl
          · cases h

theorem decoded_attributes_as_attributes_ref_spec (d : attributes.DecodedAttributes)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    attributes.DecodedAttributes.impl.as_attributes_ref d ⦃ r =>
      match r with
      | .Ok view => UAttributesRefRel view a ∧ UPProtocol.Basics.kind? a.kind = some (absOptKind view.kind)
      | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? a.kind = none ⦄ := by
  unfold attributes.DecodedAttributes.impl.as_attributes_ref
  step with decoded_attributes_kind_spec d a h as ⟨rk, hrk⟩
  cases rk with
  | Err e => rw [WP.spec_ok]; exact hrk
  | Ok ok_k =>
    step with decoded_attributes_source_spec d as ⟨src, hsrc⟩
    step with decoded_attributes_sink_spec d as ⟨dst, hdst⟩
    subst hsrc; subst hdst
    refine ⟨⟨h.id, descriptor_of_kind_some hrk, h.source, h.sink, h.priority, h.ttl,
      h.permission_level, h.commstatus, h.request_id, h.token, h.traceparent, h.encoding⟩, hrk⟩

theorem decoded_message_attributes_spec (m : attributes.DecodedMessage) :
    attributes.DecodedMessage.impl.attributes m ⦃ a => a = m.attributes ⦄ := by
  simp [attributes.DecodedMessage.impl.attributes]

theorem decoded_message_payload_spec (m : attributes.DecodedMessage)
    (w : UPProtocol.Wires.Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    attributes.DecodedMessage.impl.payload m ⦃ p => p = m.payload ∧ p.map absBytes = w.payload ⦄ := by
  simp [attributes.DecodedMessage.impl.payload, h.payload]

theorem decoded_message_as_umessage_spec (m : attributes.DecodedMessage)
    (w : UPProtocol.Wires.Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    attributes.DecodedMessage.impl.as_umessage m ⦃ r =>
      match r with
      | .Ok um => (∃ view, um.attributes = some view ∧ UAttributesRefRel view w.attributes) ∧
          um.payload.map absBytes = w.payload
      | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? w.attributes.kind = none ⦄ := by
  unfold attributes.DecodedMessage.impl.as_umessage
  step with decoded_attributes_as_attributes_ref_spec m.attributes w.attributes h.attributes
    as ⟨ra, hra⟩
  cases ra with
  | Err e => rw [WP.spec_ok]; exact hra
  | Ok view => rw [WP.spec_ok]; exact ⟨⟨view, rfl, hra.1⟩, h.payload⟩

/-! ## Equality helpers (`opt_*_eq`, `uuri_eq`, `attributes_ref_eq`, `PartialEq`) -/

theorem opt_uuid_eq_spec (a b : Option up_core.uuid.UUID) :
    attributes.opt_uuid_eq a b ⦃ r => r = decide (a.map absUuid = b.map absUuid) ⦄ := by
  unfold attributes.opt_uuid_eq
  cases a with
  | none => cases b <;> simp
  | some u =>
    cases b with
    | none => simp
    | some v =>
      step with msb_spec u as ⟨mu, _, hmu⟩
      step with msb_spec v as ⟨mv, _, hmv⟩
      by_cases hm : mu = mv
      · subst hm
        simp only [↓reduceIte]
        step with lsb_spec u as ⟨lu, _, hlu⟩
        step with lsb_spec v as ⟨lv, _, hlv⟩
        simp only [Option.map_some, Option.some.injEq, decide_eq_decide]
        constructor
        · intro hl; subst hl
          cases ha : absUuid u with | mk um ul =>
          cases hb : absUuid v with | mk vm vl =>
            rw [ha] at hmu hlu; rw [hb] at hmv hlv
            simp only at hmu hlu hmv hlv
            congr 1 <;> exact Fin.ext (by omega)
        · intro heq
          apply UScalar.eq_of_val_eq
          have := congrArg (fun x => x.lsb.val) heq
          omega
      · simp only [hm, ↓reduceIte, Option.map_some, Option.some.injEq, WP.spec_ok]
        symm; rw [decide_eq_false_iff_not]
        intro heq
        apply hm; apply UScalar.eq_of_val_eq
        have := congrArg (fun x => x.msb.val) heq
        omega

private theorem utf8_injective {s1 s2 : String} (h : s1.toUTF8.toList = s2.toUTF8.toList) :
    s1 = s2 := by
  have h1 := fromUTF8?_toUTF8_toList s1
  have h2 := fromUTF8?_toUTF8_toList s2
  rw [h] at h1; rw [h1] at h2
  exact Option.some.inj h2

theorem uuri_eq_spec (u1 u2 : up_core.uri.UUri) (s1 s2 : UUri)
    (h1 : UUriRel u1 s1) (h2 : UUriRel u2 s2) :
    attributes.uuri_eq u1 u2 ⦃ b => b = decide (s1 = s2) ⦄ := by
  unfold attributes.uuri_eq
  step with uuri_authority_bytes_spec u1 s1 h1 as ⟨a1, ha1, _⟩
  step with uuri_authority_bytes_spec u2 s2 h2 as ⟨a2, ha2, _⟩
  step with bytes_eq_spec a1 a2 as ⟨ba, hba⟩
  rw [ha1, ha2] at hba
  by_cases ha : s1.authorityName = s2.authorityName
  · have hbt : ba = true := by simp [hba, ha]
    simp only [hbt, ↓reduceIte]
    step with uuri_type_id_spec u1 s1 h1 as ⟨t1, ht1⟩
    step with uuri_type_id_spec u2 s2 h2 as ⟨t2, ht2⟩
    by_cases ht : t1 = t2
    · subst ht
      simp only [↓reduceIte]
      step with uuri_instance_id_spec u1 s1 h1 as ⟨i1, hi1⟩
      step with uuri_instance_id_spec u2 s2 h2 as ⟨i2, hi2⟩
      by_cases hi : i1 = i2
      · subst hi
        simp only [↓reduceIte]
        step with uuri_major_version_spec u1 s1 h1 as ⟨m1, hm1⟩
        step with uuri_major_version_spec u2 s2 h2 as ⟨m2, hm2⟩
        by_cases hm : m1 = m2
        · subst hm
          simp only [↓reduceIte]
          step with uuri_resource_id_spec u1 s1 h1 as ⟨r1, hr1⟩
          step with uuri_resource_id_spec u2 s2 h2 as ⟨r2, hr2⟩
          simp only [decide_eq_decide]
          constructor
          · intro hr; subst hr
            cases s1; cases s2
            simp only at ha ht1 ht2 hi1 hi2 hm1 hm2 hr1 hr2
            congr 1; exact Fin.ext (by omega); exact Fin.ext (by omega)
            exact Fin.ext (by omega); exact Fin.ext (by omega)
          · intro heq; subst heq; exact UScalar.eq_of_val_eq (by omega)
        · simp only [hm, ↓reduceIte, WP.spec_ok]; symm; rw [decide_eq_false_iff_not]
          intro heq; subst heq; exact hm (UScalar.eq_of_val_eq (by omega))
      · simp only [hi, ↓reduceIte, WP.spec_ok]; symm; rw [decide_eq_false_iff_not]
        intro heq; subst heq; exact hi (UScalar.eq_of_val_eq (by omega))
    · simp only [ht, ↓reduceIte, WP.spec_ok]; symm; rw [decide_eq_false_iff_not]
      intro heq; subst heq; exact ht (UScalar.eq_of_val_eq (by omega))
  · have hbf : ba = false := by
      rw [hba, decide_eq_false_iff_not]; intro heq; exact ha (utf8_injective heq)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; symm; rw [decide_eq_false_iff_not]
    intro heq; exact ha (congrArg UUri.authorityName heq)

theorem opt_uuri_eq_spec (o1 o2 : Option up_core.uri.UUri) (s1 s2 : Option UUri)
    (h1 : match o1, s1 with | none, none => True | some u, some s => UUriRel u s | _, _ => False)
    (h2 : match o2, s2 with | none, none => True | some u, some s => UUriRel u s | _, _ => False) :
    attributes.opt_uuri_eq o1 o2 ⦃ b => b = decide (s1 = s2) ⦄ := by
  unfold attributes.opt_uuri_eq
  cases o1 <;> cases s1
  · cases o2 <;> cases s2
    · simp
    · exact absurd h2 id
    · exact absurd h2 id
    · simp
  · exact absurd h1 id
  · exact absurd h1 id
  · cases o2 <;> cases s2
    · simp
    · exact absurd h2 id
    · exact absurd h2 id
    · exact WP.spec_mono (uuri_eq_spec _ _ _ _ h1 h2) (fun b hb => by simpa using hb)

theorem opt_u32_eq_spec (a b : Option U32) :
    attributes.opt_u32_eq a b ⦃ r => r = decide (a.map (·.val) = b.map (·.val)) ⦄ := by
  unfold attributes.opt_u32_eq
  cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    WP.spec_ok, decide_eq_decide, reduceCtorEq, decide_true, decide_false]
  exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

private theorem absI32_eq_iff (a b : I32) : absI32 a = absI32 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg Int32.toInt h
    have ha : (absI32 a).toInt = a.val := by
      unfold absI32; apply Int32.toInt_ofInt_of_le <;> scalar_tac
    have hb : (absI32 b).toInt = b.val := by
      unfold absI32; apply Int32.toInt_ofInt_of_le <;> scalar_tac
    rw [ha, hb] at hi
    exact IScalar.eq_of_val_eq hi
  · intro h; rw [h]

theorem opt_status_code_eq_spec (a b : Option up_core.status.UStatusCode) :
    attributes.opt_status_code_eq a b ⦃ r => r = decide (a.map absCode = b.map absCode) ⦄ := by
  unfold attributes.opt_status_code_eq
  cases a with
  | none => cases b <;> simp
  | some c1 =>
    cases b with
    | none => simp
    | some c2 =>
      step with ustatuscode_raw_code_spec c1 as ⟨r1, hr1⟩
      step with ustatuscode_raw_code_spec c2 as ⟨r2, hr2⟩
      subst hr1; subst hr2
      simp only [Option.map_some, Option.some.injEq, decide_eq_decide]
      exact (absI32_eq_iff c1.raw c2.raw).symm

theorem opt_encoding_eq_spec (a b : Option up_core.attributes.encoding.EncodingId) :
    attributes.opt_encoding_eq a b ⦃ r => r = decide (a.map (·.val) = b.map (·.val)) ⦄ := by
  unfold attributes.opt_encoding_eq
  cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    WP.spec_ok, decide_eq_decide, reduceCtorEq, decide_true, decide_false]
  exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem opt_kind_eq_spec (a b : Option up_core.attributes.kind.UMessageType) :
    attributes.opt_kind_eq a b ⦃ r =>
      r = decide ((UPProtocol.Basics.descriptor (absOptKind a)).1 =
        (UPProtocol.Basics.descriptor (absOptKind b)).1) ⦄ := by
  unfold attributes.opt_kind_eq
  cases a with
  | none =>
    cases b with
    | none => simp [absOptKind, UPProtocol.Basics.descriptor]
    | some kb => cases kb <;> simp [absOptKind, UPProtocol.Basics.descriptor]
  | some ka =>
    cases b with
    | none => cases ka <;> simp [absOptKind, UPProtocol.Basics.descriptor]
    | some kb =>
      step with umessagetype_to_i32_spec ka as ⟨ia, hia⟩
      step with umessagetype_to_i32_spec kb as ⟨ib, hib⟩
      simp only [absKind] at hia hib
      rw [← hia, ← hib]
      simp only [decide_eq_decide]
      exact (absI32_eq_iff ia ib).symm

private theorem opt_utf8_eq_iff {x y : Option (Slice U8)} {s1 s2 : Option String}
    (hx : x.map absBytes = s1.map (fun s => s.toUTF8.toList))
    (hy : y.map absBytes = s2.map (fun s => s.toUTF8.toList)) :
    x.map absBytes = y.map absBytes ↔ s1 = s2 := by
  rw [hx, hy]
  cases s1 <;> cases s2 <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq, iff_self]
  exact ⟨utf8_injective, fun h => by rw [h]⟩

private theorem fin_opt_eq_iff {m : Nat} {x y : Option (Fin m)} :
    x.map (·.val) = y.map (·.val) ↔ x = y := by
  cases x <;> cases y <;> simp [Fin.ext_iff]

theorem attributes_ref_eq_spec (r1 r2 : up_core.attributes.header.UAttributesRef)
    (a1 a2 : UPProtocol.Wires.Protobuf.DecodedAttributes)
    (h1 : UAttributesRefRel r1 a1) (h2 : UAttributesRefRel r2 a2) :
    attributes.attributes_ref_eq r1 r2 ⦃ b => b = decide (a1 = a2) ⦄ := by
  unfold attributes.attributes_ref_eq
  step with opt_kind_eq_spec r1.kind r2.kind as ⟨bk, hbk⟩
  rw [h1.kind, h2.kind] at hbk
  by_cases hk : a1.kind = a2.kind
  · simp only [hk, decide_true] at hbk; subst hbk; simp only [↓reduceIte]
    step with opt_uuid_eq_spec r1.id r2.id as ⟨bi, hbi⟩
    rw [h1.id, h2.id] at hbi
    by_cases hi : a1.id = a2.id
    · simp only [hi, decide_true] at hbi; subst hbi; simp only [↓reduceIte]
      step with opt_uuri_eq_spec r1.source r2.source a1.source a2.source h1.source h2.source as ⟨bs, hbs⟩
      by_cases hs : a1.source = a2.source
      · simp only [hs, decide_true] at hbs; subst hbs; simp only [↓reduceIte]
        step with opt_uuri_eq_spec r1.sink r2.sink a1.sink a2.sink h1.sink h2.sink as ⟨bd, hbd⟩
        by_cases hd : a1.sink = a2.sink
        · simp only [hd, decide_true] at hbd; subst hbd; simp only [↓reduceIte]
          by_cases hp : r1.priority = r2.priority
          · have hpa : a1.priority = a2.priority := by rw [← h1.priority, ← h2.priority, hp]
            simp only [hp, ↓reduceIte]
            by_cases ht : r1.ttl = r2.ttl
            · have hta : a1.ttl = a2.ttl := Fin.ext (by rw [← h1.ttl, ← h2.ttl, ht])
              simp only [ht, ↓reduceIte]
              step with opt_u32_eq_spec r1.permission_level r2.permission_level as ⟨bp, hbp⟩
              simp only [h1.permission_level, h2.permission_level, fin_opt_eq_iff] at hbp
              by_cases hpl : a1.permissionLevel = a2.permissionLevel
              · simp only [hpl, decide_true] at hbp; subst hbp; simp only [↓reduceIte]
                step with opt_bytes_eq_spec r1.token r2.token as ⟨btok, hbtok⟩
                by_cases htok : a1.token = a2.token
                · have hbt : btok = true := by
                    simp [hbtok, opt_utf8_eq_iff h1.token h2.token, htok]
                  subst hbt; simp only [↓reduceIte]
                  step with opt_uuid_eq_spec r1.request_id r2.request_id as ⟨brid, hbrid⟩
                  rw [h1.request_id, h2.request_id] at hbrid
                  by_cases hrid : a1.requestId = a2.requestId
                  · simp only [hrid, decide_true] at hbrid; subst hbrid; simp only [↓reduceIte]
                    step with opt_status_code_eq_spec r1.commstatus r2.commstatus as ⟨bcs, hbcs⟩
                    rw [h1.commstatus, h2.commstatus] at hbcs
                    by_cases hcs : a1.commstatus = a2.commstatus
                    · simp only [hcs, decide_true] at hbcs; subst hbcs; simp only [↓reduceIte]
                      step with opt_bytes_eq_spec r1.traceparent r2.traceparent as ⟨btr, hbtr⟩
                      by_cases htr : a1.traceparent = a2.traceparent
                      · have hbtr' : btr = true := by
                          simp [hbtr, opt_utf8_eq_iff h1.traceparent h2.traceparent, htr]
                        subst hbtr'; simp only [↓reduceIte]
                        step with opt_encoding_eq_spec r1.encoding r2.encoding as ⟨benc, hbenc⟩
                        simp only [h1.encoding, h2.encoding, fin_opt_eq_iff] at hbenc
                        rw [hbenc]; simp only [decide_eq_decide]
                        cases a1; cases a2
                        simp only at hk hi hs hd hpa hta hpl htok hrid hcs htr
                        subst hk hi hs hd hpa hta hpl htok hrid hcs htr
                        simp
                      · have hbtr' : btr = false := by
                          rw [hbtr, decide_eq_false_iff_not]; intro heq
                          exact htr ((opt_utf8_eq_iff h1.traceparent h2.traceparent).mp heq)
                        subst hbtr'; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                        symm; rw [decide_eq_false_iff_not]
                        intro heq; exact htr (congrArg DecodedAttributes.traceparent heq)
                    · rw [decide_eq_false hcs] at hbcs; subst hbcs
                      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      symm; rw [decide_eq_false_iff_not]
                      intro heq; exact hcs (congrArg DecodedAttributes.commstatus heq)
                  · rw [decide_eq_false hrid] at hbrid; subst hbrid
                    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    symm; rw [decide_eq_false_iff_not]
                    intro heq; exact hrid (congrArg DecodedAttributes.requestId heq)
                · have hbf : btok = false := by
                    rw [hbtok, decide_eq_false_iff_not]; intro heq
                    exact htok ((opt_utf8_eq_iff h1.token h2.token).mp heq)
                  subst hbf; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                  symm; rw [decide_eq_false_iff_not]
                  intro heq; exact htok (congrArg DecodedAttributes.token heq)
              · rw [decide_eq_false hpl] at hbp; subst hbp
                simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                symm; rw [decide_eq_false_iff_not]
                intro heq; exact hpl (congrArg DecodedAttributes.permissionLevel heq)
            · simp only [ht, ↓reduceIte, WP.spec_ok]
              symm; rw [decide_eq_false_iff_not]
              intro heq; exact ht (UScalar.eq_of_val_eq (by
                have := congrArg (fun x => x.ttl.val) heq; rw [h1.ttl, h2.ttl]; exact this))
          · simp only [hp, ↓reduceIte, WP.spec_ok]
            symm; rw [decide_eq_false_iff_not]
            intro heq; exact hp ((absI32_eq_iff _ _).mp (by
              rw [h1.priority, h2.priority]; exact congrArg DecodedAttributes.priority heq))
        · rw [decide_eq_false hd] at hbd; subst hbd
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          symm; rw [decide_eq_false_iff_not]
          intro heq; exact hd (congrArg DecodedAttributes.sink heq)
      · rw [decide_eq_false hs] at hbs; subst hbs
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        symm; rw [decide_eq_false_iff_not]
        intro heq; exact hs (congrArg DecodedAttributes.source heq)
    · rw [decide_eq_false hi] at hbi; subst hbi
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      symm; rw [decide_eq_false_iff_not]
      intro heq; exact hi (congrArg DecodedAttributes.id heq)
  · rw [decide_eq_false hk] at hbk; subst hbk
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro heq; exact hk (congrArg DecodedAttributes.kind heq)

theorem decoded_attributes_eq_spec (d1 d2 : attributes.DecodedAttributes)
    (a1 a2 : UPProtocol.Wires.Protobuf.DecodedAttributes)
    (h1 : DecodedAttributesRel d1 a1) (h2 : DecodedAttributesRel d2 a2) :
    attributes.DecodedAttributes.Insts.CoreCmpPartialEqDecodedAttributes.eq d1 d2 ⦃ b =>
      b = decide (a1 = a2) ⦄ := by
  unfold attributes.DecodedAttributes.Insts.CoreCmpPartialEqDecodedAttributes.eq
  step with opt_uuid_eq_spec d1.id d2.id as ⟨bi, hbi⟩
  rw [h1.id, h2.id] at hbi
  by_cases hi : a1.id = a2.id
  · simp only [hi, decide_true] at hbi; subst hbi; simp only [↓reduceIte]
    by_cases hk : d1.kind_raw = d2.kind_raw
    · have hka : a1.kind = a2.kind := by rw [← h1.kind_raw, ← h2.kind_raw, hk]
      simp only [hk, ↓reduceIte]
      step with decoded_attributes_source_spec d1 as ⟨s1, hs1⟩
      step with decoded_attributes_source_spec d2 as ⟨s2, hs2⟩
      subst hs1; subst hs2
      step with opt_uuri_eq_spec d1.source d2.source a1.source a2.source h1.source h2.source as ⟨bs, hbs⟩
      by_cases hs : a1.source = a2.source
      · simp only [hs, decide_true] at hbs; subst hbs; simp only [↓reduceIte]
        step with decoded_attributes_sink_spec d1 as ⟨k1, hk1⟩
        step with decoded_attributes_sink_spec d2 as ⟨k2, hk2⟩
        subst hk1; subst hk2
        step with opt_uuri_eq_spec d1.sink d2.sink a1.sink a2.sink h1.sink h2.sink as ⟨bd, hbd⟩
        by_cases hd : a1.sink = a2.sink
        · simp only [hd, decide_true] at hbd; subst hbd; simp only [↓reduceIte]
          by_cases hp : d1.priority = d2.priority
          · have hpa : a1.priority = a2.priority := by rw [← h1.priority, ← h2.priority, hp]
            simp only [hp, ↓reduceIte]
            by_cases ht : d1.ttl = d2.ttl
            · have hta : a1.ttl = a2.ttl := Fin.ext (by rw [← h1.ttl, ← h2.ttl, ht])
              simp only [ht, ↓reduceIte]
              step with opt_u32_eq_spec d1.permission_level d2.permission_level as ⟨bp, hbp⟩
              simp only [h1.permission_level, h2.permission_level, fin_opt_eq_iff] at hbp
              by_cases hpl : a1.permissionLevel = a2.permissionLevel
              · simp only [hpl, decide_true] at hbp; subst hbp; simp only [↓reduceIte]
                step with opt_status_code_eq_spec d1.commstatus d2.commstatus as ⟨bcs, hbcs⟩
                rw [h1.commstatus, h2.commstatus] at hbcs
                by_cases hcs : a1.commstatus = a2.commstatus
                · simp only [hcs, decide_true] at hbcs; subst hbcs; simp only [↓reduceIte]
                  step with opt_uuid_eq_spec d1.request_id d2.request_id as ⟨brid, hbrid⟩
                  rw [h1.request_id, h2.request_id] at hbrid
                  by_cases hrid : a1.requestId = a2.requestId
                  · simp only [hrid, decide_true] at hbrid; subst hbrid; simp only [↓reduceIte]
                    step with opt_bytes_eq_spec d1.token d2.token as ⟨btok, hbtok⟩
                    by_cases htok : a1.token = a2.token
                    · have hbt : btok = true := by
                        simp [hbtok, opt_utf8_eq_iff h1.token h2.token, htok]
                      subst hbt; simp only [↓reduceIte]
                      step with opt_bytes_eq_spec d1.traceparent d2.traceparent as ⟨btr, hbtr⟩
                      by_cases htr : a1.traceparent = a2.traceparent
                      · have hbtr' : btr = true := by
                          simp [hbtr, opt_utf8_eq_iff h1.traceparent h2.traceparent, htr]
                        subst hbtr'; simp only [↓reduceIte]
                        step with opt_encoding_eq_spec d1.encoding d2.encoding as ⟨benc, hbenc⟩
                        simp only [h1.encoding, h2.encoding, fin_opt_eq_iff] at hbenc
                        rw [hbenc]; simp only [decide_eq_decide]
                        cases a1; cases a2
                        simp only at hi hka hs hd hpa hta hpl hcs hrid htok htr
                        subst hi hka hs hd hpa hta hpl hcs hrid htok htr
                        simp
                      · have hbtr' : btr = false := by
                          rw [hbtr, decide_eq_false_iff_not]; intro heq
                          exact htr ((opt_utf8_eq_iff h1.traceparent h2.traceparent).mp heq)
                        subst hbtr'; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                        symm; rw [decide_eq_false_iff_not]
                        intro heq; exact htr (congrArg DecodedAttributes.traceparent heq)
                    · have hbf : btok = false := by
                        rw [hbtok, decide_eq_false_iff_not]; intro heq
                        exact htok ((opt_utf8_eq_iff h1.token h2.token).mp heq)
                      subst hbf; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      symm; rw [decide_eq_false_iff_not]
                      intro heq; exact htok (congrArg DecodedAttributes.token heq)
                  · rw [decide_eq_false hrid] at hbrid; subst hbrid
                    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    symm; rw [decide_eq_false_iff_not]
                    intro heq; exact hrid (congrArg DecodedAttributes.requestId heq)
                · rw [decide_eq_false hcs] at hbcs; subst hbcs
                  simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                  symm; rw [decide_eq_false_iff_not]
                  intro heq; exact hcs (congrArg DecodedAttributes.commstatus heq)
              · rw [decide_eq_false hpl] at hbp; subst hbp
                simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                symm; rw [decide_eq_false_iff_not]
                intro heq; exact hpl (congrArg DecodedAttributes.permissionLevel heq)
            · simp only [ht, ↓reduceIte, WP.spec_ok]
              symm; rw [decide_eq_false_iff_not]
              intro heq; exact ht (UScalar.eq_of_val_eq (by
                have := congrArg (fun x => x.ttl.val) heq; rw [h1.ttl, h2.ttl]; exact this))
          · simp only [hp, ↓reduceIte, WP.spec_ok]
            symm; rw [decide_eq_false_iff_not]
            intro heq; exact hp ((absI32_eq_iff _ _).mp (by
              rw [h1.priority, h2.priority]; exact congrArg DecodedAttributes.priority heq))
        · rw [decide_eq_false hd] at hbd; subst hbd
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          symm; rw [decide_eq_false_iff_not]
          intro heq; exact hd (congrArg DecodedAttributes.sink heq)
      · rw [decide_eq_false hs] at hbs; subst hbs
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        symm; rw [decide_eq_false_iff_not]
        intro heq; exact hs (congrArg DecodedAttributes.source heq)
    · simp only [hk, ↓reduceIte, WP.spec_ok]
      symm; rw [decide_eq_false_iff_not]
      intro heq; exact hk ((absI32_eq_iff _ _).mp (by
        rw [h1.kind_raw, h2.kind_raw]; exact congrArg DecodedAttributes.kind heq))
  · rw [decide_eq_false hi] at hbi; subst hbi
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro heq; exact hi (congrArg DecodedAttributes.id heq)

theorem decoded_message_eq_spec (m1 m2 : attributes.DecodedMessage)
    (w1 w2 : UPProtocol.Wires.Protobuf.WireMessage)
    (h1 : DecodedMessageRel m1 w1) (h2 : DecodedMessageRel m2 w2) :
    attributes.DecodedMessage.Insts.CoreCmpPartialEqDecodedMessage.eq m1 m2 ⦃ b =>
      b = decide (w1 = w2) ⦄ := by
  unfold attributes.DecodedMessage.Insts.CoreCmpPartialEqDecodedMessage.eq
  step with decoded_attributes_eq_spec m1.attributes m2.attributes w1.attributes w2.attributes
    h1.attributes h2.attributes as ⟨ba, hba⟩
  by_cases ha : w1.attributes = w2.attributes
  · simp only [ha, decide_true] at hba; subst hba; simp only [↓reduceIte]
    step with opt_bytes_eq_spec m1.payload m2.payload as ⟨bp, hbp⟩
    rw [h1.payload, h2.payload] at hbp
    rw [hbp]; simp only [decide_eq_decide]
    cases w1; cases w2; simp only at ha; subst ha; simp
  · rw [decide_eq_false ha] at hba; subst hba
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro heq; exact ha (congrArg WireMessage.attributes heq)

/-! ## Encoding helpers (`add_len`, `opt_*_len`, `put_opt_*`, `encoded_uattributes_len`, `write_uattributes_at`) -/

theorem add_len_spec (total delta : Usize) :
    attributes.add_len total delta ⦃ r =>
      match r with
      | .Ok s => s.val = total.val + delta.val ∧ total.val + delta.val ≤ Usize.max
      | .Err e => e = .OutputTooSmall ∧ Usize.max < total.val + delta.val ⦄ := by
  unfold attributes.add_len
  have hadd := Usize.checked_add_bv_spec total delta
  cases hc : Usize.checked_add total delta with
  | none =>
    rw [hc] at hadd; simp only at hadd
    simp only [lift, bind_ok]
    rw [WP.spec_ok]
    exact ⟨rfl, by omega⟩
  | some s =>
    rw [hc] at hadd
    simp only [lift, bind_ok]
    rw [WP.spec_ok]
    exact ⟨hadd.2.1, hadd.1⟩

private theorem uuid_block_len_eq (key : UInt8) (u : UUID) :
    (Protobuf.block key (Protobuf.uuid u)).length = (Protobuf.uuid u).length + 2 := by
  have hle : (Protobuf.uuid u).length ≤ 18 := by
    have hw : ∀ (k : UInt8) (w : Fin (2 ^ 64)), (Protobuf.word k w).length ≤ 9 := by
      intro k w
      by_cases h : w.val = 0
      · rw [word_zero k w h]; simp
      · rw [word_nonzero k w h]; simp [little_length]
    have h1 := hw 9 u.msb; have h2 := hw 17 u.lsb
    simp only [Protobuf.uuid, List.length_append]; omega
  have hv : (varint 5 (Protobuf.uuid u).length).length = 1 := by
    rw [varint]; simp [show (Protobuf.uuid u).length < 128 by omega]
  simp only [Protobuf.block, List.length_cons, List.length_append, hv]
  omega

theorem opt_uuid_len_spec (id : Option up_core.uuid.UUID) :
    attributes.opt_uuid_len id ⦃ n =>
      (∀ key : UInt8,
        n.val = (((id.map absUuid).map (fun i => Protobuf.block key (Protobuf.uuid i))).getD []).length) ∧
      n.val ≤ 20 ⦄ := by
  unfold attributes.opt_uuid_len
  cases id with
  | none => rw [WP.spec_ok]; exact ⟨fun _ => rfl, by simp⟩
  | some u =>
    step with uuid_message_spec u as ⟨buf, len, _, _, hcases, hlen⟩
    have hw : (core.num.Usize.wrapping_add len 2#usize).val = len.val + 2 :=
      usize_wadd_small len 2#usize (by simp; omega)
    refine ⟨fun key => ?_, by omega⟩
    simp only [Option.map_some, Option.getD_some, uuid_block_len_eq, hw, hlen]

theorem put_opt_uuid_spec (out : Slice U8) (offset : Usize) (key : U8) (id : Option up_core.uuid.UUID)
    (hoff : offset.val ≤ out.length) :
    attributes.put_opt_uuid out offset key id ⦃ r =>
      Emit true out offset.val
        (((id.map absUuid).map (fun i => Protobuf.block (UInt8.ofNat key.val) (Protobuf.uuid i))).getD []) r ⦄ := by
  unfold attributes.put_opt_uuid
  cases id with
  | none =>
    simp only [Option.map_none, Option.getD_none, WP.spec_ok]
    exact emit_empty out offset hoff
  | some u =>
    step with uuid_message_spec u as ⟨buf, len, hbytes, _, hcases, hlen⟩
    simp only [lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get]
    have hle18 : len.val ≤ (Array.to_slice buf).val.length := by simp [Array.to_slice]; omega
    simp only [hle18, ↓reduceIte, bind_ok]
    let head := Slice.from ((Array.to_slice buf).val.slice 0 len.val) (by scalar_tac)
    have hhead_len : head.length = len.val := by
      simp only [head, Slice.length, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
        List.length_take, Array.to_slice]
      have : buf.val.length = 18 := by simp
      omega
    have hhead_bytes : absBytes head = Protobuf.uuid (absUuid u) := by
      rw [← hbytes]
      simp only [head, absBytes, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
        Array.to_slice, List.map_take]
    apply WP.spec_mono (put_block_spec out offset key head)
    intro r hr
    have hlt31 : head.length < 2 ^ 31 := by omega
    rw [decide_eq_true hlt31] at hr
    have hbeq : UInt8.ofNat key.val :: varint 10 head.length ++ absBytes head =
        Protobuf.block (UInt8.ofNat key.val) (Protobuf.uuid (absUuid u)) := by
      rw [hhead_bytes, Protobuf.block, ← hlen, ← hhead_len, varint_ten_eq_five _ (by omega)]
    rw [hbeq] at hr
    exact hr

theorem opt_uuri_len_spec (o : Option up_core.uri.UUri) (s : Option UUri)
    (h : match o, s with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False) :
    attributes.opt_uuri_len o ⦃ r =>
      ∃ n, r = some n ∧ n.val ≤ 149 ∧
        ∀ key : UInt8,
          n.val = ((s.map (fun u => Protobuf.block key (Protobuf.uri u))).getD []).length ⦄ := by
  unfold attributes.opt_uuri_len
  cases o <;> cases s <;> try exact absurd h id
  · simp only [WP.spec_ok]; exact ⟨0#usize, rfl, by simp, fun _ => rfl⟩
  · rename_i ru su
    step with encoded_uuri_len_spec ru su h as ⟨o1, n, ho1, hn, hn146⟩
    subst ho1
    step with block_len_for_spec n as ⟨o2, ho2⟩
    cases o2 with
    | none => omega
    | some total =>
      obtain ⟨h31, htot, hblk⟩ := ho2
      have hv : (varint 5 n.val).length ≤ 2 := by
        rw [varint]; split
        · simp
        · rw [varint]; simp [show n.val / 128 < 128 by omega]
      exact ⟨total, rfl, by omega, fun key => hblk key (Protobuf.uri su) hn.symm⟩

theorem put_opt_uuri_spec (out : Slice U8) (offset : Usize) (key : U8)
    (o : Option up_core.uri.UUri) (s : Option UUri)
    (h : match o, s with | none, none => True | some ru, some su => UUriRel ru su | _, _ => False)
    (hoff : offset.val ≤ out.length) :
    attributes.put_opt_uuri out offset key o ⦃ r =>
      Emit true out offset.val
        ((s.map (fun u => Protobuf.block (UInt8.ofNat key.val) (Protobuf.uri u))).getD []) r ⦄ := by
  unfold attributes.put_opt_uuri
  cases o <;> cases s <;> try exact absurd h id
  · simp only [Option.map_none, Option.getD_none, WP.spec_ok]
    exact emit_empty out offset hoff
  · rename_i ru su
    step with encoded_uuri_len_spec ru su h as ⟨o1, n, ho1, hn, hn146⟩
    subst ho1
    step with representable_len_u64_spec n as ⟨o2, ho2⟩
    have hlt31 : n.val < 2 ^ 31 := by omega
    simp only [hlt31, ↓reduceIte] at ho2
    cases o2 with
    | none => simp at ho2
    | some len64 =>
      simp only [Option.map_some, Option.some.injEq] at ho2
      step with put_byte_spec out offset key as ⟨o3, out1, hr1⟩
      have e1 := emit_of_wrote hr1
      have hblock_shape : Protobuf.block (UInt8.ofNat key.val) (Protobuf.uri su) =
          [UInt8.ofNat key.val] ++ varint 5 (Protobuf.uri su).length ++ Protobuf.uri su := rfl
      rw [Option.map_some, Option.getD_some, hblock_shape]
      cases o3 with
      | none =>
        simp only [WP.spec_ok]
        simpa [List.append_assoc] using emit_stop true
          (varint 5 (Protobuf.uri su).length ++ Protobuf.uri su) e1
      | some next =>
        have hv10 : varint 10 len64.val = varint 5 (Protobuf.uri su).length := by
          rw [ho2, hn]; exact varint_ten_eq_five _ (by omega)
        have hpv := put_varint_spec out1 next len64 (emit_off_le_at e1)
        rw [hv10] at hpv
        step with hpv as ⟨o4, out2, hr2⟩
        have e2 := emit_seq e1 (emit_of_wrote hr2)
        simp only [Bool.and_self] at e2
        cases o4 with
        | none =>
          simp only [WP.spec_ok]
          exact emit_stop true (Protobuf.uri su) e2
        | some body_start =>
          apply WP.spec_mono (write_uuri_at_spec ru su h out2 body_start (emit_off_le_at e2))
          intro r3 hr3
          simpa [List.append_assoc] using emit_seq e2 hr3

theorem int32_scalar_len_spec (v : I32) :
    attributes.int32_scalar_len v ⦃ n =>
      (∀ key : UInt8,
        n.val = (if absI32 v = 0 then ([] : Bytes) else key :: int32Bytes (absI32 v)).length) ∧
      n.val ≤ 11 ⦄ := by
  unfold attributes.int32_scalar_len
  by_cases h0 : v = 0#i32
  · subst h0; simp only [↓reduceIte, WP.spec_ok]; exact ⟨fun _ => by simp [absI32], by simp⟩
  · have ha0 : absI32 v ≠ 0 := fun h => h0 ((absI32_eq_iff v 0#i32).mp h)
    simp only [h0, ↓reduceIte]
    step with sign_extend_i32_spec v as ⟨ext, _, hext⟩
    step with write_varint_spec ext as ⟨arr, sz, _, _, _, hsz10, hszlen⟩
    rw [hext] at hszlen
    have hw : (core.num.Usize.wrapping_add sz 1#usize).val = sz.val + 1 :=
      usize_wadd_small sz 1#usize (by simp; omega)
    refine ⟨fun key => ?_, by omega⟩
    simp only [ha0, ↓reduceIte, List.length_cons, hw, hszlen]

theorem put_int32_scalar_spec (out : Slice U8) (offset : Usize) (key : U8) (v : I32)
    (hoff : offset.val ≤ out.length) :
    attributes.put_int32_scalar out offset key v ⦃ r =>
      Emit true out offset.val
        (if absI32 v = 0 then ([] : Bytes) else UInt8.ofNat key.val :: int32Bytes (absI32 v)) r ⦄ := by
  unfold attributes.put_int32_scalar
  by_cases h0 : v = 0#i32
  · subst h0
    simp only [absI32, ↓reduceIte, WP.spec_ok]
    exact emit_empty out offset hoff
  · have ha0 : absI32 v ≠ 0 := fun h => h0 ((absI32_eq_iff v 0#i32).mp h)
    simp only [h0, ha0, ↓reduceIte]
    step with put_byte_spec out offset key as ⟨o1, out1, hr1⟩
    have e1 := emit_of_wrote hr1
    have hshape : UInt8.ofNat key.val :: int32Bytes (absI32 v) =
        [UInt8.ofNat key.val] ++ int32Bytes (absI32 v) := rfl
    rw [hshape]
    cases o1 with
    | none => simp only [WP.spec_ok]; exact emit_stop true (int32Bytes (absI32 v)) e1
    | some next =>
      step with sign_extend_i32_spec v as ⟨ext, _, hext⟩
      have hpv := put_varint_spec out1 next ext (emit_off_le_at e1)
      rw [hext] at hpv
      apply WP.spec_mono hpv
      intro r2 hr2
      exact emit_seq e1 (emit_of_wrote hr2)

theorem opt_varint_len_spec (v : Option U64) :
    attributes.opt_varint_len v ⦃ n =>
      (∀ key : UInt8,
        n.val = ((v.map (fun x => key :: varint 10 x.val)).getD []).length) ∧
      n.val ≤ 11 ⦄ := by
  unfold attributes.opt_varint_len
  cases v with
  | none => rw [WP.spec_ok]; exact ⟨fun _ => rfl, by simp⟩
  | some x =>
    step with write_varint_spec x as ⟨arr, sz, _, _, _, hsz10, hszlen⟩
    have hw : (core.num.Usize.wrapping_add sz 1#usize).val = sz.val + 1 :=
      usize_wadd_small sz 1#usize (by simp; omega)
    refine ⟨fun key => ?_, by omega⟩
    simp only [Option.map_some, Option.getD_some, List.length_cons, hw, hszlen]

theorem put_opt_varint_spec (out : Slice U8) (offset : Usize) (key : U8) (v : Option U64)
    (hoff : offset.val ≤ out.length) :
    attributes.put_opt_varint out offset key v ⦃ r =>
      Emit true out offset.val
        ((v.map (fun x => UInt8.ofNat key.val :: varint 10 x.val)).getD []) r ⦄ := by
  unfold attributes.put_opt_varint
  cases v with
  | none =>
    simp only [Option.map_none, Option.getD_none, WP.spec_ok]
    exact emit_empty out offset hoff
  | some x =>
    step with put_byte_spec out offset key as ⟨o1, out1, hr1⟩
    have e1 := emit_of_wrote hr1
    have hshape : UInt8.ofNat key.val :: varint 10 x.val =
        [UInt8.ofNat key.val] ++ varint 10 x.val := rfl
    simp only [Option.map_some, Option.getD_some, hshape]
    cases o1 with
    | none => simp only [WP.spec_ok]; exact emit_stop true (varint 10 x.val) e1
    | some next =>
      apply WP.spec_mono (put_varint_spec out1 next x (emit_off_le_at e1))
      intro r2 hr2
      exact emit_seq e1 (emit_of_wrote hr2)

theorem opt_utf8_len_spec (text : Option (Slice U8)) :
    attributes.opt_utf8_len text ⦃ r =>
      match text with
      | none => r = .Ok 0#usize
      | some bs =>
        match Protobuf.string? (absBytes bs) with
        | none => r = .Err .InvalidUtf8
        | some s =>
          if bs.length < 2 ^ 31 then
            ∃ n, r = .Ok n ∧
              ∀ key : UInt8, n.val = (Protobuf.block key s.toUTF8.toList).length
          else r = .Err .MessageTooLong ⦄ := by
  unfold attributes.opt_utf8_len
  cases text with
  | none => simp [WP.spec_ok]
  | some bs =>
    have hsl : (Slice.len bs).val = bs.length := Slice.len_val bs
    step with utf8_range_spec bs 0#usize (Slice.len bs) (by simp) (by rw [hsl]) as ⟨b, hb⟩
    rw [hsl, absRange_full] at hb
    cases hs : Protobuf.string? (absBytes bs) with
    | none =>
      rw [hs] at hb; simp [hb]
    | some s =>
      rw [hs] at hb; simp only [Option.isSome_some] at hb
      have hsbytes : s.toUTF8.toList = absBytes bs := string?_toUTF8 hs
      simp only [hb, ↓reduceIte]
      step with block_len_spec bs as ⟨ob, hob⟩
      cases ob with
      | none =>
        rw [WP.spec_ok, ite_eq_right (by omega)]
      | some n =>
        obtain ⟨h31, hlen⟩ := hob
        rw [WP.spec_ok, ite_eq_left h31]
        refine ⟨n, rfl, fun key => ?_⟩
        rw [hsbytes, Protobuf.block, List.length_append, List.length_cons, absBytes_length,
          ← varint_ten_eq_five _ (by omega), hlen]
        omega

theorem put_opt_block_spec (out : Slice U8) (offset : Usize) (key : U8)
    (data : Option (Slice U8)) (hoff : offset.val ≤ out.length)
    (h31 : ∀ bs, data = some bs → bs.length < 2 ^ 31) :
    attributes.put_opt_block out offset key data ⦃ r =>
      Emit true out offset.val
        ((data.map (fun bs => Protobuf.block (UInt8.ofNat key.val) (absBytes bs))).getD []) r ⦄ := by
  unfold attributes.put_opt_block
  cases data with
  | none =>
    simp only [Option.map_none, Option.getD_none, WP.spec_ok]
    exact emit_empty out offset hoff
  | some bs =>
    have hl := h31 bs rfl
    apply WP.spec_mono (put_block_spec out offset key bs)
    intro r hr
    rw [decide_eq_true hl] at hr
    have hb : UInt8.ofNat key.val :: varint 10 bs.length ++ absBytes bs =
        Protobuf.block (UInt8.ofNat key.val) (absBytes bs) := by
      rw [Protobuf.block, absBytes_length, varint_ten_eq_five _ (by omega)]
    rw [hb] at hr
    simpa using hr

theorem kind_wire_i32_spec (k : Option up_core.attributes.kind.UMessageType) :
    attributes.kind_wire_i32 k ⦃ r => absI32 r = (UPProtocol.Basics.descriptor (absOptKind k)).1 ⦄ := by
  unfold attributes.kind_wire_i32
  cases k with
  | none => simp [absI32, absOptKind, UPProtocol.Basics.descriptor]
  | some mk => exact umessagetype_to_i32_spec mk

theorem opt_u32_to_u64_spec (v : Option U32) :
    attributes.opt_u32_to_u64 v ⦃ o =>
      o.map (·.val) = v.map (·.val) ∧ ∀ x, o = some x → x.val < 2 ^ 32 ⦄ := by
  unfold attributes.opt_u32_to_u64
  cases v with
  | none => simp [WP.spec_ok]
  | some x =>
    simp only [lift, bind_ok, WP.spec_ok, Option.map_some, core.convert.num.FromU64U32.from_val_eq,
      true_and]
    intro y hy; simp only [Option.some.injEq] at hy; subst hy
    rw [core.convert.num.FromU64U32.from_val_eq]
    have := x.hBounds; simpa [u32_size] using this

theorem opt_commstatus_to_u64_spec (v : Option up_core.status.UStatusCode) :
    attributes.opt_commstatus_to_u64 v ⦃ o =>
      o.map (fun x => varint 10 x.val) = v.map (fun c => int32Bytes (absCode c)) ⦄ := by
  unfold attributes.opt_commstatus_to_u64
  cases v with
  | none => simp [WP.spec_ok]
  | some c =>
    step with ustatuscode_raw_code_spec c as ⟨rc, hrc⟩
    subst hrc
    step with sign_extend_i32_spec c.raw as ⟨ext, _, hext⟩
    simp [hext, absCode, absI32]

theorem opt_encoding_to_u64_spec (v : Option up_core.attributes.encoding.EncodingId) :
    attributes.opt_encoding_to_u64 v ⦃ o =>
      o.map (·.val) = v.map (·.val) ∧ ∀ x, o = some x → x.val < 65536 ⦄ := by
  unfold attributes.opt_encoding_to_u64
  cases v with
  | none => simp [WP.spec_ok]
  | some e =>
    simp only [lift, bind_ok, WP.spec_ok, Option.map_some, core.convert.num.FromU64U16.from_val_eq,
      true_and]
    intro y hy; simp only [Option.some.injEq] at hy; subst hy
    rw [core.convert.num.FromU64U16.from_val_eq]
    have := e.hBounds; simpa [u16_size] using this

/-! ## `encoded_uattributes_len`, `write_uattributes_at`, `encode_uattributes`, `encode_umessage` -/

private theorem string_toUTF8_size_eq (s : String) : s.toUTF8.size = s.toUTF8.toList.length := by
  simp only [byteArray_toList_eq_data, ByteArray.size, Array.length_toList]

private theorem uattributes_rep_of_rel (v : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : UAttributesRefRel v a) :
    attributesRepresentable a =
      (a.token.all (fun s => decide (s.toUTF8.size < 2 ^ 31)) &&
       a.traceparent.all (fun s => decide (s.toUTF8.size < 2 ^ 31))) := by
  unfold attributesRepresentable
  have hsrc : a.source.all (fun u => decide (u.authorityName.toUTF8.size < 2 ^ 31 ∧ (Protobuf.uri u).length < 2 ^ 31)) = true := by
    cases hvs : v.source <;> cases has : a.source
    · rfl
    · have := h.source; rw [hvs, has] at this; exact absurd this id
    · have := h.source; rw [hvs, has] at this; exact absurd this id
    · rename_i ru su
      have hr : UUriRel ru su := by have := h.source; rwa [hvs, has] at this
      have hauth : su.authorityName.toUTF8.toList.length ≤ 128 := by
        rw [← hr.auth_bytes, List.length_take]; exact le_trans (Nat.min_le_left _ _) hr.auth_bounds
      have huri := uri_length_le_146 su hauth
      simp only [Option.all_some, decide_eq_true_eq, string_toUTF8_size_eq]
      omega
  have hdst : a.sink.all (fun u => decide (u.authorityName.toUTF8.size < 2 ^ 31 ∧ (Protobuf.uri u).length < 2 ^ 31)) = true := by
    cases hvs : v.sink <;> cases has : a.sink
    · rfl
    · have := h.sink; rw [hvs, has] at this; exact absurd this id
    · have := h.sink; rw [hvs, has] at this; exact absurd this id
    · rename_i ru su
      have hr : UUriRel ru su := by have := h.sink; rwa [hvs, has] at this
      have hauth : su.authorityName.toUTF8.toList.length ≤ 128 := by
        rw [← hr.auth_bytes, List.length_take]; exact le_trans (Nat.min_le_left _ _) hr.auth_bounds
      have huri := uri_length_le_146 su hauth
      simp only [Option.all_some, decide_eq_true_eq, string_toUTF8_size_eq]
      omega
  rw [hsrc, hdst]; rfl

private theorem utf8_len_eval (vo : Option (Slice U8)) (so : Option String) (key : UInt8)
    (res : core.result.Result Usize message.EncodeError)
    (hres : match vo with
      | none => res = .Ok 0#usize
      | some bs => match Protobuf.string? (absBytes bs) with
        | none => res = .Err .InvalidUtf8
        | some s => if bs.length < 2 ^ 31 then ∃ n, res = .Ok n ∧
            ∀ k : UInt8, n.val = (Protobuf.block k s.toUTF8.toList).length
          else res = .Err .MessageTooLong)
    (hrel : vo.map absBytes = so.map (fun s => s.toUTF8.toList)) :
    match res with
    | .Ok n => so.all (fun s : String => decide (s.toUTF8.size < 2 ^ 31)) = true ∧
        n.val = ((so.map (fun s : String => Protobuf.block key s.toUTF8.toList)).getD []).length
    | .Err .MessageTooLong => so.all (fun s : String => decide (s.toUTF8.size < 2 ^ 31)) = false
    | .Err _ => False := by
  cases vo with
  | none =>
    cases so with
    | none => subst hres; simp
    | some s => simp at hrel
  | some bs =>
    cases so with
    | none => simp at hrel
    | some s =>
      simp only [Option.map_some, Option.some.injEq] at hrel
      have hstr : Protobuf.string? (absBytes bs) = some s := by
        rw [hrel]; exact fromUTF8?_toUTF8_toList s
      have hlen_eq : bs.length = s.toUTF8.size := by
        rw [string_toUTF8_size_eq, ← hrel, absBytes_length]
      dsimp only at hres
      rw [hstr] at hres
      dsimp only at hres
      by_cases h31 : bs.length < 2 ^ 31
      · rw [ite_eq_left h31] at hres
        obtain ⟨n, rfl, hn⟩ := hres
        simp only [Option.all_some, Option.map_some, Option.getD_some, decide_eq_true_eq]
        exact ⟨by omega, hn key⟩
      · rw [ite_eq_right h31] at hres
        subst hres
        simp only [Option.all_some, decide_eq_false_iff_not]; omega

theorem encoded_uattributes_len_spec (v : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : UAttributesRefRel v a) :
    attributes.encoded_uattributes_len v ⦃ r =>
      match r with
      | .Ok n => attributesRepresentable a = true ∧ n.val = (Protobuf.uattributes a).length
      | .Err .OutputTooSmall => attributesRepresentable a = true ∧
          Usize.max < (Protobuf.uattributes a).length
      | .Err .MessageTooLong => attributesRepresentable a = false
      | .Err _ => False ⦄ := by
  unfold attributes.encoded_uattributes_len
  step with opt_utf8_len_spec v.token as ⟨rtok, hrtok⟩
  have htok := utf8_len_eval v.token a.token 82 rtok hrtok h.token
  cases rtok with
  | Err e =>
    cases e <;> try exact absurd htok id
    rw [WP.spec_ok, uattributes_rep_of_rel v a h, htok]; rfl
  | Ok tok_len =>
    obtain ⟨htok_rep, htok_val⟩ := htok
    step with opt_utf8_len_spec v.traceparent as ⟨rtr, hrtr⟩
    have htr := utf8_len_eval v.traceparent a.traceparent 90 rtr hrtr h.traceparent
    cases rtr with
    | Err e =>
      cases e <;> try exact absurd htr id
      rw [WP.spec_ok, uattributes_rep_of_rel v a h, htr]; simp
    | Ok tr_len =>
      obtain ⟨htr_rep, htr_val⟩ := htr
      have hrep : attributesRepresentable a = true := by
        rw [uattributes_rep_of_rel v a h, htok_rep, htr_rep]; rfl
      step with opt_uuri_len_spec v.source a.source h.source as ⟨os, src_len, hos, hsrc149, hsrc_val⟩
      subst hos
      step with opt_uuri_len_spec v.sink a.sink h.sink as ⟨od, dst_len, hod, hdst149, hdst_val⟩
      subst hod
      step with opt_uuid_len_spec v.id as ⟨id_len, hid_len, h1b⟩
      step with kind_wire_i32_spec v.kind as ⟨kw, hkw⟩
      step with int32_scalar_len_spec kw as ⟨kind_len, hkind_len, h2b⟩
      simp only [lift, bind_ok]
      step with int32_scalar_len_spec v.priority as ⟨prio_len, hprio_len, h5b⟩
      have httl64 : (core.convert.num.FromU64U32.from v.ttl).val = a.ttl.val := by
        rw [core.convert.num.FromU64U32.from_val_eq, h.ttl]
      step with scalar_len_spec (core.convert.num.FromU64U32.from v.ttl)
        (by rw [httl64]; have := a.ttl.isLt; omega) as ⟨ttl_len, httl_len⟩
      step with opt_u32_to_u64_spec v.permission_level as ⟨opl, hopl_val, hopl_lt⟩
      step with opt_varint_len_spec opl as ⟨pl_len, hpl_len, h7b⟩
      step with opt_commstatus_to_u64_spec v.commstatus as ⟨ocs, hocs⟩
      step with opt_varint_len_spec ocs as ⟨cs_len, hcs_len, h8b⟩
      step with opt_uuid_len_spec v.request_id as ⟨rid_len, hrid_len, h9b⟩
      step with opt_encoding_to_u64_spec v.encoding as ⟨oenc, hoenc_val, hoenc_lt⟩
      step with opt_varint_len_spec oenc as ⟨enc_len, henc_len, h12b⟩
      -- Each fixed field matches its Protobuf.uattributes piece:
      have h1 := hid_len 10; rw [h.id] at h1
      have h2 := hkind_len 16; rw [hkw, h.kind] at h2
      have h3 := hsrc_val 26
      have h4 := hdst_val 34
      have h5 := hprio_len 40; rw [h.priority] at h5
      have h6 := (httl_len 48).1; rw [httl64] at h6
      have h6b := (httl_len 48).2
      have h7 : pl_len.val = ((a.permissionLevel.map (fun n => 56 :: varint 5 n.val)).getD []).length := by
        rw [hpl_len 56]
        have hpeq := h.permission_level
        cases hvp : v.permission_level <;> cases ho : opl <;> cases hap : a.permissionLevel <;>
          simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
            Option.some.injEq, reduceCtorEq]
        rename_i x y z
        have hlt := z.isLt
        rw [varint_ten_eq_five z.val (by omega)]
      have h8 : cs_len.val = ((a.commstatus.map (fun c => 64 :: int32Bytes c)).getD []).length := by
        rw [hcs_len 64]
        have hceq := h.commstatus
        cases hvc : v.commstatus <;> cases ho : ocs <;> cases hac : a.commstatus <;>
          simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
            Option.some.injEq, reduceCtorEq]
      have h9 := hrid_len 74; rw [h.request_id] at h9
      have h12 : enc_len.val = ((a.encoding.map (fun e => 96 :: varint 5 e.val)).getD []).length := by
        rw [henc_len 96]
        have heeq := h.encoding
        cases hve : v.encoding <;> cases ho : oenc <;> cases hae : a.encoding <;>
          simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
            Option.some.injEq, reduceCtorEq]
        rename_i x y z
        have hlt := z.isLt
        rw [varint_ten_eq_five z.val (by omega)]
      have w1 := usize_wadd_small id_len kind_len (by omega)
      have w2 := usize_wadd_small (core.num.Usize.wrapping_add id_len kind_len) src_len (by omega)
      have w3 := usize_wadd_small (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add id_len kind_len) src_len) dst_len (by omega)
      have w4 := usize_wadd_small _ prio_len (by rw [w3]; omega)
      have w5 := usize_wadd_small _ ttl_len (by rw [w4]; omega)
      have w6 := usize_wadd_small _ pl_len (by rw [w5]; omega)
      have w7 := usize_wadd_small _ cs_len (by rw [w6]; omega)
      have w8 := usize_wadd_small _ rid_len (by rw [w7]; omega)
      have w9 := usize_wadd_small _ enc_len (by rw [w8]; omega)
      have hwsum :
          (core.num.Usize.wrapping_add
            (core.num.Usize.wrapping_add
              (core.num.Usize.wrapping_add
                (core.num.Usize.wrapping_add
                  (core.num.Usize.wrapping_add
                    (core.num.Usize.wrapping_add
                      (core.num.Usize.wrapping_add
                        (core.num.Usize.wrapping_add
                          (core.num.Usize.wrapping_add id_len kind_len)
                          src_len) dst_len) prio_len) ttl_len) pl_len) cs_len) rid_len) enc_len).val =
          id_len.val + kind_len.val + src_len.val + dst_len.val + prio_len.val +
            ttl_len.val + pl_len.val + cs_len.val + rid_len.val + enc_len.val := by
        rw [w9, w8, w7, w6, w5, w4, w3, w2, w1]
      have htot_eq :
          (core.num.Usize.wrapping_add
            (core.num.Usize.wrapping_add
              (core.num.Usize.wrapping_add
                (core.num.Usize.wrapping_add
                  (core.num.Usize.wrapping_add
                    (core.num.Usize.wrapping_add
                      (core.num.Usize.wrapping_add
                        (core.num.Usize.wrapping_add
                          (core.num.Usize.wrapping_add id_len kind_len)
                          src_len) dst_len) prio_len) ttl_len) pl_len) cs_len) rid_len) enc_len).val +
          tok_len.val + tr_len.val = (Protobuf.uattributes a).length := by
        rw [hwsum]
        unfold Protobuf.uattributes
        simp only [List.length_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, htok_val, htr_val, h12]
        omega
      step with add_len_spec
        (core.num.Usize.wrapping_add
          (core.num.Usize.wrapping_add
            (core.num.Usize.wrapping_add
              (core.num.Usize.wrapping_add
                (core.num.Usize.wrapping_add
                  (core.num.Usize.wrapping_add
                    (core.num.Usize.wrapping_add
                      (core.num.Usize.wrapping_add
                        (core.num.Usize.wrapping_add id_len kind_len)
                        src_len) dst_len) prio_len) ttl_len) pl_len) cs_len) rid_len) enc_len)
        tok_len as ⟨r1, hr1⟩
      cases r1 with
      | Err e =>
        obtain ⟨rfl, hgt⟩ := hr1
        rw [WP.spec_ok]
        exact ⟨hrep, by omega⟩
      | Ok with_tok =>
        obtain ⟨hwt, _⟩ := hr1
        step with add_len_spec with_tok tr_len as ⟨r2, hr2⟩
        cases r2 with
        | Err e =>
          obtain ⟨rfl, hgt⟩ := hr2
          exact ⟨hrep, by omega⟩
        | Ok tot =>
          obtain ⟨htot, _⟩ := hr2
          exact ⟨hrep, by omega⟩

theorem write_uattributes_at_spec (v : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : UAttributesRefRel v a)
    (hrep : attributesRepresentable a = true)
    (out : Slice U8) (initial : Usize) (hinit : initial.val ≤ out.length) :
    attributes.write_uattributes_at v out initial ⦃ r =>
      Emit true out initial.val (Protobuf.uattributes a) r ⦄ := by
  unfold attributes.write_uattributes_at Protobuf.uattributes
  have hrep' := hrep
  rw [uattributes_rep_of_rel v a h, Bool.and_eq_true] at hrep'
  have htok31 : ∀ bs, v.token = some bs → bs.length < 2 ^ 31 := by
    intro bs hbs
    cases hat : a.token with
    | none => have := h.token; rw [hbs, hat] at this; simp at this
    | some s =>
      have h1 := hrep'.1; rw [hat] at h1; simp only [Option.all_some, decide_eq_true_eq] at h1
      have h2 := h.token; rw [hbs, hat] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [← absBytes_length, h2, ← string_toUTF8_size_eq]; exact h1
  have htr31 : ∀ bs, v.traceparent = some bs → bs.length < 2 ^ 31 := by
    intro bs hbs
    cases hat : a.traceparent with
    | none => have := h.traceparent; rw [hbs, hat] at this; simp at this
    | some s =>
      have h1 := hrep'.2; rw [hat] at h1; simp only [Option.all_some, decide_eq_true_eq] at h1
      have h2 := h.traceparent; rw [hbs, hat] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [← absBytes_length, h2, ← string_toUTF8_size_eq]; exact h1
  -- Helper: chain `Emit true` across sequential writes
  rw [attr_id_key_eq]
  have h1 := put_opt_uuid_spec out initial 10#u8 v.id hinit
  rw [h.id] at h1
  step with h1 as ⟨o1, out1, hr1⟩
  cases o1 with
  | none =>
    simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ hr1
  | some off1 =>
    step with kind_wire_i32_spec v.kind as ⟨kw, hkw⟩
    rw [attr_type_key_eq]
    have h2 := put_int32_scalar_spec out1 off1 16#u8 kw (emit_off_le_at hr1)
    rw [hkw, h.kind] at h2
    step with h2 as ⟨o2, out2, hr2⟩
    have e2 := emit_seq hr1 hr2; simp only [Bool.and_self] at e2
    cases o2 with
    | none =>
      simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e2
    | some off2 =>
      rw [attr_source_key_eq]
      step with put_opt_uuri_spec out2 off2 26#u8 v.source a.source h.source (emit_off_le_at e2)
        as ⟨o3, out3, hr3⟩
      have e3 := emit_seq e2 hr3; simp only [Bool.and_self] at e3
      cases o3 with
      | none =>
        simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e3
      | some off3 =>
        rw [attr_sink_key_eq]
        step with put_opt_uuri_spec out3 off3 34#u8 v.sink a.sink h.sink (emit_off_le_at e3)
          as ⟨o4, out4, hr4⟩
        have e4 := emit_seq e3 hr4; simp only [Bool.and_self] at e4
        cases o4 with
        | none =>
          simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e4
        | some off4 =>
          rw [attr_priority_key_eq]
          have h5 := put_int32_scalar_spec out4 off4 40#u8 v.priority (emit_off_le_at e4)
          rw [h.priority] at h5
          step with h5 as ⟨o5, out5, hr5⟩
          have e5 := emit_seq e4 hr5; simp only [Bool.and_self] at e5
          cases o5 with
          | none =>
            simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e5
          | some off5 =>
            simp only [lift, bind_ok]
            have httl64 : (core.convert.num.FromU64U32.from v.ttl).val = a.ttl.val := by
              rw [core.convert.num.FromU64U32.from_val_eq, h.ttl]
            rw [attr_ttl_key_eq]
            have h6 := put_scalar_spec out5 off5 48#u8 (core.convert.num.FromU64U32.from v.ttl)
              (emit_off_le_at e5) (by rw [httl64]; have := a.ttl.isLt; omega)
            rw [httl64] at h6
            step with h6 as ⟨o6, out6, hr6⟩
            have e6 := emit_seq e5 (emit_of_wrote hr6); simp only [Bool.and_self] at e6
            cases o6 with
            | none =>
              simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e6
            | some off6 =>
              step with opt_u32_to_u64_spec v.permission_level as ⟨opl, hopl_val, hopl_lt⟩
              rw [attr_permission_level_key_eq]
              have h7 := put_opt_varint_spec out6 off6 56#u8 opl (emit_off_le_at e6)
              have h7_eq : (opl.map (fun x => (56 : UInt8) :: varint 10 x.val)).getD [] =
                  (a.permissionLevel.map (fun n => (56 : UInt8) :: varint 5 n.val)).getD [] := by
                have hpeq := h.permission_level
                cases hvp : v.permission_level <;> cases ho : opl <;> cases hap : a.permissionLevel <;>
                  simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
                    Option.some.injEq, reduceCtorEq]
                rename_i x y z
                have hlt := z.isLt
                rw [varint_ten_eq_five z.val (by omega)]
              rw [show UInt8.ofNat (56#u8).val = (56 : UInt8) from rfl, h7_eq] at h7
              step with h7 as ⟨o7, out7, hr7⟩
              have e7 := emit_seq e6 hr7; simp only [Bool.and_self] at e7
              cases o7 with
              | none =>
                simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e7
              | some off7 =>
                step with opt_commstatus_to_u64_spec v.commstatus as ⟨ocs, hocs⟩
                rw [attr_commstatus_key_eq]
                have h8 := put_opt_varint_spec out7 off7 64#u8 ocs (emit_off_le_at e7)
                have h8_eq : (ocs.map (fun x => (64 : UInt8) :: varint 10 x.val)).getD [] =
                    (a.commstatus.map (fun c => (64 : UInt8) :: int32Bytes c)).getD [] := by
                  have hceq := h.commstatus
                  cases hvc : v.commstatus <;> cases ho : ocs <;> cases hac : a.commstatus <;>
                    simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
                      Option.some.injEq, reduceCtorEq]
                rw [show UInt8.ofNat (64#u8).val = (64 : UInt8) from rfl, h8_eq] at h8
                step with h8 as ⟨o8, out8, hr8⟩
                have e8 := emit_seq e7 hr8; simp only [Bool.and_self] at e8
                cases o8 with
                | none =>
                  simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e8
                | some off8 =>
                  rw [attr_reqid_key_eq]
                  have h9 := put_opt_uuid_spec out8 off8 74#u8 v.request_id (emit_off_le_at e8)
                  rw [h.request_id] at h9
                  step with h9 as ⟨o9, out9, hr9⟩
                  have e9 := emit_seq e8 hr9; simp only [Bool.and_self] at e9
                  cases o9 with
                  | none =>
                    simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e9
                  | some off9 =>
                    rw [attr_token_key_eq]
                    have h10 := put_opt_block_spec out9 off9 82#u8 v.token (emit_off_le_at e9) htok31
                    have h10_eq : (v.token.map (fun bs => Protobuf.block 82 (absBytes bs))).getD [] =
                        (a.token.map (fun s => Protobuf.block 82 s.toUTF8.toList)).getD [] := by
                      have := h.token
                      cases hvt : v.token <;> cases hat : a.token <;> simp_all
                    rw [show UInt8.ofNat (82#u8).val = (82 : UInt8) from rfl, h10_eq] at h10
                    step with h10 as ⟨o10, out10, hr10⟩
                    have e10 := emit_seq e9 hr10; simp only [Bool.and_self] at e10
                    cases o10 with
                    | none =>
                      simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e10
                    | some off10 =>
                      rw [attr_traceparent_key_eq]
                      have h11 := put_opt_block_spec out10 off10 90#u8 v.traceparent
                        (emit_off_le_at e10) htr31
                      have h11_eq : (v.traceparent.map (fun bs => Protobuf.block 90 (absBytes bs))).getD [] =
                          (a.traceparent.map (fun s => Protobuf.block 90 s.toUTF8.toList)).getD [] := by
                        have := h.traceparent
                        cases hvt : v.traceparent <;> cases hat : a.traceparent <;> simp_all
                      rw [show UInt8.ofNat (90#u8).val = (90 : UInt8) from rfl, h11_eq] at h11
                      step with h11 as ⟨o11, out11, hr11⟩
                      have e11 := emit_seq e10 hr11; simp only [Bool.and_self] at e11
                      cases o11 with
                      | none =>
                        simp only [WP.spec_ok]; simpa [List.append_assoc] using emit_stop true _ e11
                      | some off11 =>
                        step with opt_encoding_to_u64_spec v.encoding as ⟨oenc, hoenc_val, hoenc_lt⟩
                        rw [attr_encoding_key_eq]
                        have h12 := put_opt_varint_spec out11 off11 96#u8 oenc (emit_off_le_at e11)
                        have h12_eq : (oenc.map (fun x => (96 : UInt8) :: varint 10 x.val)).getD [] =
                            (a.encoding.map (fun e => (96 : UInt8) :: varint 5 e.val)).getD [] := by
                          have heeq := h.encoding
                          cases hve : v.encoding <;> cases ho : oenc <;> cases hae : a.encoding <;>
                            simp_all only [Option.map_none, Option.map_some, Option.getD_none,
                              Option.getD_some, Option.some.injEq, reduceCtorEq]
                          rename_i x y z
                          have hlt := z.isLt
                          rw [varint_ten_eq_five z.val (by omega)]
                        rw [show UInt8.ofNat (96#u8).val = (96 : UInt8) from rfl, h12_eq] at h12
                        apply WP.spec_mono h12
                        intro r12 hr12
                        simpa [List.append_assoc] using emit_seq e11 hr12

theorem encode_uattributes_spec (v : up_core.attributes.header.UAttributesRef)
    (a : UPProtocol.Wires.Protobuf.DecodedAttributes) (h : UAttributesRefRel v a) (out : Slice U8) :
    attributes.encode_uattributes v out ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, Protobuf.writeAttributes? a = some bs ∧
          n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
          Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (e = .OutputTooSmall → ∀ bs, Protobuf.writeAttributes? a = some bs → out.length < bs.length) ∧
          (e ≠ .OutputTooSmall → Protobuf.writeAttributes? a = none) ⦄ := by
  unfold attributes.encode_uattributes Protobuf.writeAttributes?
  step with encoded_uattributes_len_spec v a h as ⟨rl, hrl⟩
  cases rl with
  | Err e =>
    cases e with
    | OutputTooSmall =>
      obtain ⟨hrep, hgt⟩ := hrl
      have hmax := slice_len_le_max out
      rw [WP.spec_ok]
      refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
      simp only [hrep, ↓reduceIte, Option.some.injEq] at hbs; subst hbs; omega
    | MessageTooLong =>
      rw [WP.spec_ok, hrl]
      exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩
    | DetailTooLong _ => exact absurd hrl id
    | InvalidDetail _ _ => exact absurd hrl id
    | InvalidUtf8 => exact absurd hrl id
  | Ok total =>
    obtain ⟨hrep, htot⟩ := hrl
    by_cases hgt : (Protobuf.uattributes a).length > out.length
    · have hgt' : total > Slice.len out := by
        change total.val > (Slice.len out).val; rw [htot]; simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte, hrep]
      rw [WP.spec_ok]
      refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
      cases Option.some.inj hbs; exact hgt
    · have hle : (Protobuf.uattributes a).length ≤ out.length := by omega
      have hgt' : ¬ total > Slice.len out := by
        change ¬ total.val > (Slice.len out).val; rw [htot]; simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte]
      step with write_uattributes_at_spec v a h hrep out 0#usize (by simp) as ⟨ow, out1, hwr⟩
      obtain ⟨hlen1, hwr1⟩ := hwr
      dsimp only at hlen1 hwr1
      rw [ite_eq_left ⟨rfl, by simpa using hle⟩] at hwr1
      obtain ⟨⟨m, hm, hmv⟩, hsp⟩ := hwr1
      subst hm
      simp only [hrep, ↓reduceIte]
      rw [WP.spec_ok]
      exact ⟨Protobuf.uattributes a, rfl, by simpa using hmv, hle, hlen1, hsp⟩

/-- Refinement relation between a Rust `up_core::UMessage` and a spec
`UPProtocol.Wires.Protobuf.WireMessage` (where `attributes = none` denotes empty `{}`). -/
structure UMessageRel (m : up_core.attributes.header.UMessage)
    (w : UPProtocol.Wires.Protobuf.WireMessage) : Prop where
  attributes : match m.attributes with
    | none => w.attributes = {}
    | some v => UAttributesRefRel v w.attributes
  payload : m.payload.map absBytes = w.payload

private theorem umessage_finish_no_attrs
    (m : up_core.attributes.header.UMessage) (w : UPProtocol.Wires.Protobuf.WireMessage)
    (h : UMessageRel m w) (out : Slice U8) (pl : Usize) (pay_arg : Option (Slice U8))
    (hpay_arg : pay_arg = m.payload)
    (hrep_a : attributesRepresentable w.attributes = true)
    (hab_empty : (Protobuf.uattributes w.attributes).isEmpty = true)
    (hp_rep : w.payload.all (fun p => decide (p.length < 2 ^ 31)) = true)
    (hpl : pl.val = ((w.payload.map (Protobuf.block 18)).getD []).length)
    (hp31 : ∀ bs, m.payload = some bs → bs.length < 2 ^ 31) :
    (do
      let r ← attributes.add_len 0#usize pl
      match r with
      | core.result.Result.Ok sum =>
        let i := Slice.len out
        if sum > i then ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out)
        else
          let (o, out1) ← attributes.put_opt_block out 0#usize attributes.MSG_PAYLOAD_KEY pay_arg
          match o with
          | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out1)
          | some written => ok (core.result.Result.Ok written, out1)
      | core.result.Result.Err _ => ok (r, out)) ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
          n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
          Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (e = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
          (e ≠ .OutputTooSmall → Protobuf.writeMessage? w = none) ⦄ := by
  subst hpay_arg
  have hab_len0 : (Protobuf.uattributes w.attributes).length = 0 :=
    List.isEmpty_iff_length_eq_zero.mp hab_empty
  have hrep_true : Protobuf.messageRepresentable w = true := by
    unfold Protobuf.messageRepresentable
    rw [hrep_a, hp_rep, decide_eq_true (by omega)]; rfl
  have hmsg_eq : Protobuf.umessage w = (w.payload.map (Protobuf.block 18)).getD [] := by
    unfold Protobuf.umessage; simp [hab_empty]
  have hwm : Protobuf.writeMessage? w = some (Protobuf.umessage w) := by
    unfold Protobuf.writeMessage?; rw [hrep_true]; rfl
  step with add_len_spec 0#usize pl as ⟨rtot, hrtot⟩
  cases rtot with
  | Err e =>
    obtain ⟨rfl, hgt⟩ := hrtot
    have hmax := slice_len_le_max out
    rw [WP.spec_ok, hwm]
    refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
    cases Option.some.inj hbs
    rw [hmsg_eq]; have : (0#usize).val = 0 := rfl; omega
  | Ok total =>
    obtain ⟨htot, _⟩ := hrtot
    have htot_eq : total.val = (Protobuf.umessage w).length := by
      rw [htot, hmsg_eq, hpl]; simp
    by_cases hgt : (Protobuf.umessage w).length > out.length
    · have hgt' : total > Slice.len out := by
        change total.val > (Slice.len out).val; rw [htot_eq]
        simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte]
      rw [WP.spec_ok, hwm]
      refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
      cases Option.some.inj hbs; exact hgt
    · have hle : (Protobuf.umessage w).length ≤ out.length := by omega
      have hgt' : ¬ total > Slice.len out := by
        change ¬ total.val > (Slice.len out).val; rw [htot_eq]
        simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte]
      have hpay_eq : (m.payload.map (fun bs => Protobuf.block 18 (absBytes bs))).getD [] =
          Protobuf.umessage w := by
        rw [hmsg_eq]; have := h.payload
        cases hmp : m.payload <;> cases hwp : w.payload <;> simp_all
      rw [msg_payload_key_eq]
      have h6 := put_opt_block_spec out 0#usize 18#u8 m.payload (by simp) hp31
      rw [show UInt8.ofNat (18#u8).val = (18 : UInt8) from rfl, hpay_eq] at h6
      step with h6 as ⟨o2, out1, hr2⟩
      obtain ⟨hlen1, hwr1⟩ := hr2
      dsimp only at hlen1 hwr1
      rw [ite_eq_left ⟨rfl, by simpa using hle⟩] at hwr1
      obtain ⟨⟨written, hw_eq, hw_val⟩, hsp⟩ := hwr1
      subst hw_eq
      rw [WP.spec_ok, hwm]
      exact ⟨Protobuf.umessage w, rfl, by simpa using hw_val, hle, hlen1, hsp⟩

private theorem umessage_finish_with_attrs
    (m : up_core.attributes.header.UMessage) (w : UPProtocol.Wires.Protobuf.WireMessage)
    (h : UMessageRel m w) (out : Slice U8)
    (attrs : up_core.attributes.header.UAttributesRef) (alen afl pl : Usize)
    (pay_arg : Option (Slice U8))
    (hrel : UAttributesRefRel attrs w.attributes)
    (hpay_arg : pay_arg = m.payload)
    (hrep_a : attributesRepresentable w.attributes = true)
    (hlen_a : alen.val = (Protobuf.uattributes w.attributes).length)
    (hpos : 0 < alen.val)
    (ha31 : (Protobuf.uattributes w.attributes).length < 2 ^ 31)
    (hafl : afl.val = (Protobuf.block 10 (Protobuf.uattributes w.attributes)).length)
    (hp_rep : w.payload.all (fun p => decide (p.length < 2 ^ 31)) = true)
    (hpl : pl.val = ((w.payload.map (Protobuf.block 18)).getD []).length)
    (hp31 : ∀ bs, m.payload = some bs → bs.length < 2 ^ 31) :
    (do
      let r ← attributes.add_len afl pl
      match r with
      | core.result.Result.Ok sum =>
        let i := Slice.len out
        if sum > i then ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out)
        else
          let o ← message.representable_len_u64 alen
          match o with
          | none => ok (core.result.Result.Err message.EncodeError.MessageTooLong, out)
          | some len64 =>
            let (o1, out1) ← message.put_byte out 0#usize attributes.MSG_ATTRIBUTES_KEY
            match o1 with
            | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out1)
            | some next =>
              let (o2, out2) ← message.put_varint out1 next len64
              match o2 with
              | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out2)
              | some body_start =>
                let (o3, out3) ← attributes.write_uattributes_at attrs out2 body_start
                match o3 with
                | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out3)
                | some after_attrs =>
                  let (o4, out4) ← attributes.put_opt_block out3 after_attrs attributes.MSG_PAYLOAD_KEY pay_arg
                  match o4 with
                  | none => ok (core.result.Result.Err message.EncodeError.OutputTooSmall, out4)
                  | some written => ok (core.result.Result.Ok written, out4)
      | core.result.Result.Err _ => ok (r, out)) ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
          n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
          Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (e = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
          (e ≠ .OutputTooSmall → Protobuf.writeMessage? w = none) ⦄ := by
  subst hpay_arg
  have hemp : (Protobuf.uattributes w.attributes).isEmpty = false := by
    cases hab : Protobuf.uattributes w.attributes <;> simp_all
  have hrep_true : Protobuf.messageRepresentable w = true := by
    unfold Protobuf.messageRepresentable
    rw [hrep_a, hp_rep, decide_eq_true ha31]; rfl
  have hmsg_eq : Protobuf.umessage w =
      Protobuf.block 10 (Protobuf.uattributes w.attributes) ++
        (w.payload.map (Protobuf.block 18)).getD [] := by
    unfold Protobuf.umessage; simp [hemp]
  have hwm : Protobuf.writeMessage? w = some (Protobuf.umessage w) := by
    unfold Protobuf.writeMessage?; rw [hrep_true]; rfl
  have hmsg_len : afl.val + pl.val = (Protobuf.umessage w).length := by
    rw [hmsg_eq, List.length_append, hafl, hpl]
  have hblk_len : (Protobuf.block 10 (Protobuf.uattributes w.attributes)).length =
      1 + (varint 5 (Protobuf.uattributes w.attributes).length).length +
        (Protobuf.uattributes w.attributes).length := by
    rw [Protobuf.block, List.length_append, List.length_cons]; omega
  step with add_len_spec afl pl as ⟨rtot, hrtot⟩
  cases rtot with
  | Err e =>
    obtain ⟨rfl, hgt⟩ := hrtot
    have hmax := slice_len_le_max out
    rw [WP.spec_ok, hwm]
    refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
    cases Option.some.inj hbs; omega
  | Ok total =>
    obtain ⟨htot, _⟩ := hrtot
    by_cases hgt : (Protobuf.umessage w).length > out.length
    · have hgt' : total > Slice.len out := by
        change total.val > (Slice.len out).val; rw [htot, hmsg_len]
        simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte]
      rw [WP.spec_ok, hwm]
      refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
      cases Option.some.inj hbs; exact hgt
    · have hle : (Protobuf.umessage w).length ≤ out.length := by omega
      have hgt' : ¬ total > Slice.len out := by
        change ¬ total.val > (Slice.len out).val; rw [htot, hmsg_len]
        simpa [Slice.len, Slice.length] using hgt
      simp only [hgt', ↓reduceIte]
      step with representable_len_u64_spec alen as ⟨ol64, hol64⟩
      have ha31' : alen.val < 2 ^ 31 := by omega
      simp only [ha31', ↓reduceIte] at hol64
      cases ol64 with
      | none => simp at hol64
      | some len64 =>
        simp only [Option.map_some, Option.some.injEq] at hol64
        rw [msg_attributes_key_eq]
        step with put_byte_spec out 0#usize 10#u8 as ⟨o3, out1, hr3⟩
        have e3 := emit_of_wrote hr3
        have hfit1 : (0#usize).val + ([UInt8.ofNat 10] : Bytes).length ≤ out.length := by
          have : 1 ≤ (Protobuf.umessage w).length := by
            rw [hmsg_eq, List.length_append, hblk_len]; omega
          simp only [show (0#usize).val = 0 from rfl, List.length_singleton]; omega
        have ho3 : ∃ next, o3 = some next := by
          obtain ⟨_, h3⟩ := e3; rw [ite_eq_left ⟨rfl, hfit1⟩] at h3
          obtain ⟨⟨n, hn, _⟩, _⟩ := h3; exact ⟨n, hn⟩
        obtain ⟨next, rfl⟩ := ho3
        have hv10 : varint 10 len64.val = varint 5 (Protobuf.uattributes w.attributes).length := by
          rw [hol64, hlen_a]; exact varint_ten_eq_five _ (by omega)
        have hpv := put_varint_spec out1 next len64 (emit_off_le_at (initial := 0#usize) e3)
        rw [hv10] at hpv
        step with hpv as ⟨o4, out2, hr4⟩
        have e4 := emit_seq e3 (emit_of_wrote hr4); simp only [Bool.and_self] at e4
        have hfit2 : (0#usize).val +
            ([UInt8.ofNat 10] ++ varint 5 (Protobuf.uattributes w.attributes).length).length ≤
            out.length := by
          have h1 : ([UInt8.ofNat 10] ++ varint 5 (Protobuf.uattributes w.attributes).length).length =
              1 + (varint 5 (Protobuf.uattributes w.attributes).length).length := by simp; omega
          have h2 : (Protobuf.umessage w).length =
              1 + (varint 5 (Protobuf.uattributes w.attributes).length).length +
                (Protobuf.uattributes w.attributes).length +
                ((w.payload.map (Protobuf.block 18)).getD []).length := by
            rw [hmsg_eq, List.length_append, hblk_len]
          simp only [show (0#usize).val = 0 from rfl, h1]; omega
        have ho4 : ∃ body_start, o4 = some body_start := by
          obtain ⟨_, h4⟩ := e4; rw [ite_eq_left ⟨rfl, hfit2⟩] at h4
          obtain ⟨⟨n, hn, _⟩, _⟩ := h4; exact ⟨n, hn⟩
        obtain ⟨body_start, rfl⟩ := ho4
        step with write_uattributes_at_spec attrs w.attributes hrel hrep_a out2 body_start
          (emit_off_le_at (initial := 0#usize) e4) as ⟨o5, out3, hr5⟩
        have e5 := emit_seq e4 hr5; simp only [Bool.and_self] at e5
        have hfit3 : (0#usize).val +
            ([UInt8.ofNat 10] ++ varint 5 (Protobuf.uattributes w.attributes).length ++
              Protobuf.uattributes w.attributes).length ≤ out.length := by
          have h1 : ([UInt8.ofNat 10] ++ varint 5 (Protobuf.uattributes w.attributes).length ++
              Protobuf.uattributes w.attributes).length =
              1 + (varint 5 (Protobuf.uattributes w.attributes).length).length +
                (Protobuf.uattributes w.attributes).length := by simp; omega
          have h2 : (Protobuf.umessage w).length =
              1 + (varint 5 (Protobuf.uattributes w.attributes).length).length +
                (Protobuf.uattributes w.attributes).length +
                ((w.payload.map (Protobuf.block 18)).getD []).length := by
            rw [hmsg_eq, List.length_append, hblk_len]
          simp only [show (0#usize).val = 0 from rfl, h1]; omega
        have ho5 : ∃ after_attrs, o5 = some after_attrs := by
          obtain ⟨_, h5⟩ := e5; rw [ite_eq_left ⟨rfl, hfit3⟩] at h5
          obtain ⟨⟨n, hn, _⟩, _⟩ := h5; exact ⟨n, hn⟩
        obtain ⟨after_attrs, rfl⟩ := ho5
        have hpay_eq : (m.payload.map (fun bs => Protobuf.block 18 (absBytes bs))).getD [] =
            (w.payload.map (Protobuf.block 18)).getD [] := by
          have := h.payload
          cases hmp : m.payload <;> cases hwp : w.payload <;> simp_all
        rw [msg_payload_key_eq]
        have h6 := put_opt_block_spec out3 after_attrs 18#u8 m.payload
          (emit_off_le_at (initial := 0#usize) e5) hp31
        rw [show UInt8.ofNat (18#u8).val = (18 : UInt8) from rfl, hpay_eq] at h6
        step with h6 as ⟨o6, out4, hr6⟩
        have e6 := emit_seq e5 hr6; simp only [Bool.and_self] at e6
        have heq_bs : ([UInt8.ofNat 10] ++ varint 5 (Protobuf.uattributes w.attributes).length ++
            Protobuf.uattributes w.attributes) ++
            (w.payload.map (Protobuf.block 18)).getD [] = Protobuf.umessage w := by
          rw [hmsg_eq, Protobuf.block]
          simp [List.append_assoc]
        rw [heq_bs] at e6
        obtain ⟨hlen4, hwr4⟩ := e6
        dsimp only at hlen4 hwr4
        rw [ite_eq_left ⟨rfl, by simpa using hle⟩] at hwr4
        obtain ⟨⟨written, hw_eq, hw_val⟩, hsp⟩ := hwr4
        subst hw_eq
        rw [WP.spec_ok, hwm]
        exact ⟨Protobuf.umessage w, rfl, by simpa using hw_val, hle, hlen4, hsp⟩

private theorem umessage_payload_too_long
    (m : up_core.attributes.header.UMessage) (w : UPProtocol.Wires.Protobuf.WireMessage)
    (h : UMessageRel m w) (out : Slice U8) (bytes : Slice U8)
    (hmp : m.payload = some bytes) (hge : ¬ bytes.length < 2 ^ 31) :
    (ok (core.result.Result.Err message.EncodeError.MessageTooLong, out) :
      Result ((core.result.Result Usize message.EncodeError) × (Slice U8))) ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
          n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
          Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (e = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
          (e ≠ .OutputTooSmall → Protobuf.writeMessage? w = none) ⦄ := by
  cases hwp : w.payload with
  | none => have := h.payload; rw [hmp, hwp] at this; simp at this
  | some p =>
    have hbp : absBytes bytes = p := by
      have := h.payload; rw [hmp, hwp] at this; simpa using this
    have hbl : bytes.length = p.length := by rw [← hbp, absBytes_length]
    have hwm : Protobuf.writeMessage? w = none := by
      unfold Protobuf.writeMessage? Protobuf.messageRepresentable
      have hpf : w.payload.all (fun p => decide (p.length < 2 ^ 31)) = false := by
        rw [hwp]; simp only [Option.all_some, decide_eq_false_iff_not]; omega
      rw [hpf, Bool.and_false]; rfl
    rw [WP.spec_ok, hwm]
    exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩

theorem encode_umessage_spec (m : up_core.attributes.header.UMessage)
    (w : UPProtocol.Wires.Protobuf.WireMessage) (h : UMessageRel m w) (out : Slice U8) :
    attributes.encode_umessage m out ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, Protobuf.writeMessage? w = some bs ∧
          n.val = bs.length ∧ bs.length ≤ out.length ∧ out'.length = out.length ∧
          Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (e = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
          (e ≠ .OutputTooSmall → Protobuf.writeMessage? w = none) ⦄ := by
  unfold attributes.encode_umessage
  have hnotgt0 : ¬ (0#usize > 0#usize) := by scalar_tac
  cases hma : m.attributes with
  | none =>
    have hwa : w.attributes = {} := by have := h.attributes; rwa [hma] at this
    have hrep_empty : attributesRepresentable w.attributes = true := by rw [hwa]; decide
    have hab_empty : (Protobuf.uattributes w.attributes).isEmpty = true := by rw [hwa]; decide
    simp only [↓reduceIte, hnotgt0]
    cases hmp : m.payload with
    | none =>
      have hwp : w.payload = none := by
        have := h.payload; rw [hmp] at this
        cases hwp' : w.payload with | none => rfl | some _ => rw [hwp'] at this; simp at this
      exact umessage_finish_no_attrs m w h out 0#usize none hmp.symm hrep_empty hab_empty
        (by rw [hwp]; rfl) (by rw [hwp]; rfl) (fun _ hc => by rw [hmp] at hc; cases hc)
    | some bytes =>
      cases hwp : w.payload with
      | none => have := h.payload; rw [hmp, hwp] at this; simp at this
      | some p =>
        have hbp : absBytes bytes = p := by
          have := h.payload; rw [hmp, hwp] at this; simpa using this
        have hbl : bytes.length = p.length := by rw [← hbp, absBytes_length]
        step with block_len_spec bytes as ⟨ob, hob⟩
        cases ob with
        | none => exact umessage_payload_too_long m w h out bytes hmp (by omega)
        | some pl =>
          obtain ⟨h31, hlen⟩ := hob
          have hpl : pl.val = ((w.payload.map (Protobuf.block 18)).getD []).length := by
            rw [hwp]; simp only [Option.map_some, Option.getD_some]
            rw [Protobuf.block, List.length_append, List.length_cons, ← hbl,
              ← varint_ten_eq_five _ (by omega), hlen]; omega
          exact umessage_finish_no_attrs m w h out pl (some bytes) hmp.symm hrep_empty hab_empty
            (by rw [hwp]; simp only [Option.all_some, decide_eq_true_eq]; omega) hpl
            (fun bs hbs => by rw [hmp] at hbs; rw [← Option.some.inj hbs]; exact h31)
  | some attrs =>
    have hrel : UAttributesRefRel attrs w.attributes := by have := h.attributes; rwa [hma] at this
    step with encoded_uattributes_len_spec attrs w.attributes hrel as ⟨ra, hra⟩
    cases ra with
    | Err e =>
      cases e with
      | OutputTooSmall =>
        obtain ⟨hrep_a, hgt⟩ := hra
        have hmax := slice_len_le_max out
        rw [WP.spec_ok]
        refine ⟨rfl, fun _ bs hbs => ?_, fun hne => absurd rfl hne⟩
        unfold Protobuf.writeMessage? Protobuf.umessage at hbs
        dsimp only at hbs
        split at hbs
        · cases Option.some.inj hbs
          have hlen_le : (Protobuf.uattributes w.attributes).length ≤
              ((if (Protobuf.uattributes w.attributes).isEmpty then []
                else Protobuf.block 10 (Protobuf.uattributes w.attributes)) ++
                (w.payload.map (Protobuf.block 18)).getD []).length := by
            cases hab : Protobuf.uattributes w.attributes
            · simp
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Protobuf.block,
                List.length_append, List.length_cons]; omega
          omega
        · cases hbs
      | MessageTooLong =>
        have hwm : Protobuf.writeMessage? w = none := by
          unfold Protobuf.writeMessage? Protobuf.messageRepresentable; rw [hra]; rfl
        rw [WP.spec_ok, hwm]
        exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩
      | DetailTooLong _ => exact absurd hra id
      | InvalidDetail _ _ => exact absurd hra id
      | InvalidUtf8 => exact absurd hra id
    | Ok alen =>
      obtain ⟨hrep_a, hlen_a⟩ := hra
      by_cases h0 : alen = 0#usize
      · subst h0
        have hab_empty : (Protobuf.uattributes w.attributes).isEmpty = true :=
          List.isEmpty_iff_length_eq_zero.mpr (by rw [← hlen_a]; rfl)
        simp only [↓reduceIte, hnotgt0]
        cases hmp : m.payload with
        | none =>
          have hwp : w.payload = none := by
            have := h.payload; rw [hmp] at this
            cases hwp' : w.payload with | none => rfl | some _ => rw [hwp'] at this; simp at this
          exact umessage_finish_no_attrs m w h out 0#usize none hmp.symm hrep_a hab_empty
            (by rw [hwp]; rfl) (by rw [hwp]; rfl) (fun _ hc => by rw [hmp] at hc; cases hc)
        | some bytes =>
          cases hwp : w.payload with
          | none => have := h.payload; rw [hmp, hwp] at this; simp at this
          | some p =>
            have hbp : absBytes bytes = p := by
              have := h.payload; rw [hmp, hwp] at this; simpa using this
            have hbl : bytes.length = p.length := by rw [← hbp, absBytes_length]
            step with block_len_spec bytes as ⟨ob, hob⟩
            cases ob with
            | none => exact umessage_payload_too_long m w h out bytes hmp (by omega)
            | some pl =>
              obtain ⟨h31, hlen⟩ := hob
              have hpl : pl.val = ((w.payload.map (Protobuf.block 18)).getD []).length := by
                rw [hwp]; simp only [Option.map_some, Option.getD_some]
                rw [Protobuf.block, List.length_append, List.length_cons, ← hbl,
                  ← varint_ten_eq_five _ (by omega), hlen]; omega
              exact umessage_finish_no_attrs m w h out pl (some bytes) hmp.symm hrep_a hab_empty
                (by rw [hwp]; simp only [Option.all_some, decide_eq_true_eq]; omega) hpl
                (fun bs hbs => by rw [hmp] at hbs; rw [← Option.some.inj hbs]; exact h31)
      · have hpos : 0 < alen.val := by
          have : alen.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq hz)
          omega
        have hgt0 : alen > 0#usize := by scalar_tac
        simp only [h0, ↓reduceIte, hgt0]
        step with block_len_for_spec alen as ⟨oa, hoa⟩
        cases oa with
        | none =>
          have hwm : Protobuf.writeMessage? w = none := by
            unfold Protobuf.writeMessage? Protobuf.messageRepresentable
            have hf : decide ((Protobuf.uattributes w.attributes).length < 2 ^ 31) = false :=
              decide_eq_false (by omega)
            rw [hf, Bool.and_false, Bool.false_and]; rfl
          rw [WP.spec_ok, hwm]
          exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩
        | some afl =>
          obtain ⟨ha31', _, hblk⟩ := hoa
          have ha31 : (Protobuf.uattributes w.attributes).length < 2 ^ 31 := by omega
          have hafl : afl.val = (Protobuf.block 10 (Protobuf.uattributes w.attributes)).length :=
            hblk 10 (Protobuf.uattributes w.attributes) hlen_a.symm
          cases hmp : m.payload with
          | none =>
            have hwp : w.payload = none := by
              have := h.payload; rw [hmp] at this
              cases hwp' : w.payload with | none => rfl | some _ => rw [hwp'] at this; simp at this
            exact umessage_finish_with_attrs m w h out attrs alen afl 0#usize none hrel hmp.symm
              hrep_a hlen_a hpos ha31 hafl (by rw [hwp]; rfl) (by rw [hwp]; rfl)
              (fun _ hc => by rw [hmp] at hc; cases hc)
          | some bytes =>
            cases hwp : w.payload with
            | none => have := h.payload; rw [hmp, hwp] at this; simp at this
            | some p =>
              have hbp : absBytes bytes = p := by
                have := h.payload; rw [hmp, hwp] at this; simpa using this
              have hbl : bytes.length = p.length := by rw [← hbp, absBytes_length]
              step with block_len_spec bytes as ⟨ob, hob⟩
              cases ob with
              | none => exact umessage_payload_too_long m w h out bytes hmp (by omega)
              | some pl =>
                obtain ⟨h31, hlen⟩ := hob
                have hpl : pl.val = ((w.payload.map (Protobuf.block 18)).getD []).length := by
                  rw [hwp]; simp only [Option.map_some, Option.getD_some]
                  rw [Protobuf.block, List.length_append, List.length_cons, ← hbl,
                    ← varint_ten_eq_five _ (by omega), hlen]; omega
                exact umessage_finish_with_attrs m w h out attrs alen afl pl (some bytes) hrel
                  hmp.symm hrep_a hlen_a hpos ha31 hafl
                  (by rw [hwp]; simp only [Option.all_some, decide_eq_true_eq]; omega)
                  hpl (fun bs hbs => by rw [hmp] at hbs; rw [← Option.some.inj hbs]; exact h31)

end UpWireProtobufCore
