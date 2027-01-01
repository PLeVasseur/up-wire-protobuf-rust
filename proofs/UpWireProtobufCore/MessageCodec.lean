-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Attributes

/-!
# `ProtobufAttributesCodec`, `OwnedMessage`, and `ProtobufMessageCodec` (`codec.rs`)

Semantic refinement of the `up_core::WireCodec` implementations for owned `UAttributes` and
`OwnedMessage` (which compose directly with `up_core::encode_framed` / `up_core::decode_framed`
and outer envelopes), anchored against live `up-spec-lean4` `v0.12.1`
`UPProtocol.Spec.Wires.Protobuf.{uattributes, uattributes?, umessage, umessage?, encodingId}`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-! ## `ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP>` -/

theorem protobuf_attributes_codec_clone_spec {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    codec.ProtobufAttributesCodec.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  simp [codec.ProtobufAttributesCodec.Insts.CoreCloneClone.clone]

theorem protobuf_attributes_codec_new_spec (T R : Usize) (d : uri.UriDescriptor) :
    codec.ProtobufAttributesCodec.impl.new T R d ⦃ c => c.descriptor = d ⦄ := by
  simp [codec.ProtobufAttributesCodec.impl.new]

theorem protobuf_attributes_codec_current_spec (T R : Usize) :
    codec.ProtobufAttributesCodec.impl.CURRENT T R ⦃ c => absDesc c.descriptor = .current ⦄ := by
  unfold codec.ProtobufAttributesCodec.impl.CURRENT
  simp [codec.ProtobufAttributesCodec.impl.new, absDesc]

theorem protobuf_attributes_codec_packed_adapter_spec (T R : Usize) :
    codec.ProtobufAttributesCodec.impl.PACKED_ADAPTER T R ⦃ c =>
      absDesc c.descriptor = .packedAdapter ⦄ := by
  unfold codec.ProtobufAttributesCodec.impl.PACKED_ADAPTER
  simp [codec.ProtobufAttributesCodec.impl.new, absDesc]

theorem protobuf_attributes_codec_descriptor_spec {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    codec.ProtobufAttributesCodec.impl.descriptor c ⦃ d => d = c.descriptor ⦄ := by
  simp [codec.ProtobufAttributesCodec.impl.descriptor]

theorem protobuf_attributes_codec_eq_spec {T R : Usize}
    (a b : codec.ProtobufAttributesCodec T R) :
    codec.ProtobufAttributesCodec.Insts.CoreCmpPartialEqProtobufAttributesCodec.eq a b ⦃ r =>
      r = decide (absDesc a.descriptor = absDesc b.descriptor) ⦄ := by
  unfold codec.ProtobufAttributesCodec.Insts.CoreCmpPartialEqProtobufAttributesCodec.eq
  exact uri_descriptor_eq_spec a.descriptor b.descriptor

theorem protobuf_attributes_codec_wire_format_spec {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.wire_format c ⦃ id =>
      id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = UPProtocol.Wires.Protobuf.encodingId ⦄ := by
  simp [codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.wire_format,
    protobuf_wire_format_id_spec]

private theorem encode_err_to_status_helper {a : Protobuf.DecodedAttributes} {out : Slice U8}
    (err : message.EncodeError)
    (h8 : err = .OutputTooSmall → ∀ bs, Protobuf.writeAttributes? a = some bs → out.length < bs.length)
    (hne8 : err ≠ .OutputTooSmall → Protobuf.writeAttributes? a = none) :
    ((do let uc ← message.EncodeError.impl.to_status_code err
         ok (core.result.Result.Err uc, out)) :
      Result ((core.result.Result Usize up_core.status.UStatusCode) × (Slice U8))) ⦃ r =>
      match r with
      | (.Ok _, _) => False
      | (.Err e, out') => out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (absCode e = 8 → ∀ bs, Protobuf.writeAttributes? a = some bs → out.length < bs.length) ∧
          (absCode e ≠ 8 → Protobuf.writeAttributes? a = none) ⦄ := by
  step with encodeerror_to_status_code_spec err as ⟨uc, huc⟩
  cases err with
  | OutputTooSmall =>
    simp only [encodeErrorStatusRaw] at huc
    exact ⟨Or.inr (Or.inl huc), fun _ => h8 rfl, fun hne => absurd huc hne⟩
  | MessageTooLong =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8
  | DetailTooLong _ =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8
  | InvalidDetail _ reason =>
    have hnone : Protobuf.writeAttributes? a = none := hne8 (fun h => by cases h)
    cases reason <;> simp only [encodeErrorStatusRaw, decodeErrorStatusRaw] at huc
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inr (Or.inl huc), fun _ bs hbs => ?_, fun hne => absurd huc hne⟩
      rw [hnone] at hbs; cases hbs
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
  | InvalidUtf8 =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8

/-- `ProtobufAttributesCodec::encode` writes canonical current-descriptor `Protobuf.writeAttributes?`
atomically (rejecting `PackedAdapter` with `UNIMPLEMENTED`). -/
theorem protobuf_attributes_codec_encode_spec {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R)
    (msg : up_core.attributes.owned.UAttributes T R)
    (a : Protobuf.DecodedAttributes) (h : OwnedAttributesRel msg a) (out : Slice U8) :
    codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.encode c msg out ⦃ r =>
      match absDesc c.descriptor with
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
        ∃ e, r = (.Err e, out) ∧ absCode e = 12 ⦄ := by
  unfold codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.encode
  cases hd : c.descriptor with
  | PackedAdapter =>
    simp only [absDesc]
    step with ustatuscode_unimplemented_spec as ⟨uc, _, huc⟩
    exact ⟨uc, rfl, huc⟩
  | Current =>
    simp only [absDesc]
    step with uattributes_as_attributes_ref_spec msg a h as ⟨view, hview⟩
    obtain ⟨⟨r, out1⟩, henc, hr⟩ := ok_of_spec (encode_uattributes_spec view a hview out)
    rw [henc, bind_ok]
    simp only [uncurry_apply_pair]
    cases r with
    | Ok n =>
      rw [WP.spec_ok]; exact hr
    | Err err =>
      obtain ⟨rfl, h8, hne8⟩ := hr
      dsimp only
      apply WP.spec_mono (encode_err_to_status_helper err h8 hne8)
      rintro ⟨r0, out'⟩ hr0
      cases r0 with
      | Ok _ => exact absurd hr0 False.elim
      | Err _ => exact hr0

/-- `ProtobufAttributesCodec::decode_into` decodes wire bytes under `c.descriptor` directly into
`out`, leaving `out` unchanged on every failure. -/
theorem protobuf_attributes_codec_decode_into_spec {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) (bytes : Slice U8)
    (out : up_core.attributes.owned.UAttributes T R) :
    codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.decode_into c bytes out ⦃ r =>
      match r with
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
            ownedCapsFit T R a = false) ⦄ := by
  unfold codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.decode_into
  exact decode_uattributes_into_spec c.descriptor bytes out

/-! ## `OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>` -/

/-- Well-formedness invariant relating an `OwnedMessage` to a spec `Protobuf.WireMessage`. -/
structure OwnedMessageRel {T R P : Usize} (o : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) : Prop where
  attributes : OwnedAttributesRel o.attributes w.attributes
  payload_bounds : o.payload_len.val ≤ P.val
  payload : (if o.has_payload then some ((absArr o.payload_buf).take o.payload_len.val) else none) =
      w.payload

theorem owned_message_empty_spec (T R P : Usize) :
    codec.OwnedMessage.impl.empty T R P ⦃ o => OwnedMessageRel o { attributes := {}, payload := none } ⦄ := by
  unfold codec.OwnedMessage.impl.empty
  step with uattributes_empty_spec T R as ⟨u, hu⟩
  exact ⟨hu, by simp, by simp⟩

theorem owned_message_EMPTY_spec (T R P : Usize) :
    codec.OwnedMessage.impl.EMPTY T R P ⦃ o => OwnedMessageRel o { attributes := {}, payload := none } ⦄ := by
  unfold codec.OwnedMessage.impl.EMPTY
  exact owned_message_empty_spec T R P

theorem owned_message_attributes_spec {T R P : Usize} (o : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    codec.OwnedMessage.impl.attributes o ⦃ u =>
      u = o.attributes ∧ OwnedAttributesRel u w.attributes ⦄ := by
  simp [codec.OwnedMessage.impl.attributes, h.attributes]

theorem owned_message_payload_spec {T R P : Usize} (o : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    codec.OwnedMessage.impl.payload o ⦃ p => p.map absBytes = w.payload ⦄ := by
  unfold codec.OwnedMessage.impl.payload
  have hp := h.payload
  cases hhas : o.has_payload
  · simp only [hhas, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] at hp ⊢
    simpa using hp
  · simp only [hhas, ↓reduceIte, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get] at hp ⊢
    have hle : o.payload_len.val ≤ (Array.to_slice o.payload_buf).val.length := by
      have := h.payload_bounds
      simp only [Array.to_slice, Slice.from_val]
      have hbl : o.payload_buf.val.length = P.val := by simp
      omega
    simp only [hle, ↓reduceIte, WP.spec_ok, Option.map_some]
    rw [← hp]
    simp only [absBytes, absArr, Array.to_slice, Slice.from_val, List.slice, List.drop_zero,
      Nat.sub_zero, List.map_take]

theorem owned_message_as_umessage_spec {T R P : Usize} (o : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) (h : OwnedMessageRel o w) :
    codec.OwnedMessage.impl.as_umessage o ⦃ m => UMessageRel m w ⦄ := by
  unfold codec.OwnedMessage.impl.as_umessage
  step with uattributes_as_attributes_ref_spec o.attributes w.attributes h.attributes as ⟨ur, hur⟩
  step with owned_message_payload_spec o w h as ⟨p, hp⟩
  exact ⟨hur, hp⟩

private theorem owned_caps_false_of_copy_err {T R : Usize}
    {view : up_core.attributes.header.UAttributesRef} {a : Protobuf.DecodedAttributes}
    (hrel : UAttributesRefRel view a) {err : up_core.attributes.UAttributesError}
    (hfail : (err = .TokenTooLong ∧ ∃ s, view.token = some s ∧ ¬ TextFits T s) ∨
             (err = .TraceParentTooLong ∧ ∃ s, view.traceparent = some s ∧ ¬ TextFits R s)) :
    ownedCapsFit T R a = false := by
  unfold ownedCapsFit
  rcases hfail with ⟨_, bs, hbs, hnf⟩ | ⟨_, bs, hbs, hnf⟩
  · have htok := hrel.token
    cases hat : a.token with
    | none => rw [hbs, hat] at htok; simp at htok
    | some s =>
      rw [hbs, hat] at htok; simp only [Option.map_some, Option.some.injEq] at htok
      have hlen : s.toUTF8.toList.length = bs.length := by rw [← htok, absBytes_length]
      have hf : decide (s.toUTF8.toList.length ≤ T.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
        rw [decide_eq_false_iff_not, hlen]; exact hnf
      simp only [Option.all_some, hf, Bool.false_and]
  · have htr := hrel.traceparent
    cases hat : a.traceparent with
    | none => rw [hbs, hat] at htr; simp at htr
    | some s =>
      rw [hbs, hat] at htr; simp only [Option.map_some, Option.some.injEq] at htr
      have hlen : s.toUTF8.toList.length = bs.length := by rw [← htr, absBytes_length]
      have hf : decide (s.toUTF8.toList.length ≤ R.val ∧ s.toUTF8.toList.length ≤ 4294967295) = false := by
        rw [decide_eq_false_iff_not, hlen]; exact hnf
      simp only [Option.all_some, hf, Bool.and_false]

private theorem copy_from_umessage_no_payload {T R P : Usize}
    (self : codec.OwnedMessage T R P)
    (ur : up_core.attributes.header.UAttributesRef)
    (w : Protobuf.WireMessage) (hrel : UAttributesRefRel ur w.attributes)
    (hwp : w.payload = none) :
    (do
      let (r, u) ← up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref self.attributes ur
      match r with
      | core.result.Result.Ok _ =>
        ok (core.result.Result.Ok (),
          { self with attributes := u, payload_len := 0#usize, has_payload := false })
      | core.result.Result.Err error =>
        let uc ← up_core.attributes.UAttributesError.impl.to_status_code error
        ok (core.result.Result.Err uc, { self with attributes := u })) ⦃ r =>
      match r with
      | (.Ok _, out') => OwnedMessageRel out' w
      | (.Err e, out') => out' = self ∧ absCode e = 8 ∧
          (ownedCapsFit T R w.attributes = false ∨ ∃ p, w.payload = some p ∧ P.val < p.length) ⦄ := by
  step with uattributes_copy_from_raw_ref_spec self.attributes ur w.attributes hrel as ⟨rc, u, hrc⟩
  cases rc with
  | Ok _ =>
    rw [WP.spec_ok]
    exact ⟨hrc, by simp, by simp [hwp]⟩
  | Err err =>
    obtain ⟨hu, hfail⟩ := hrc
    step with uattributes_error_to_status_code_spec err as ⟨uc, huc⟩
    have hcode8 : absCode uc = 8 := by rcases hfail with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact huc
    refine ⟨by cases self; simp only at hu; simp [hu], hcode8, Or.inl (owned_caps_false_of_copy_err hrel hfail)⟩

private theorem copy_from_umessage_with_payload {T R P : Usize}
    (self : codec.OwnedMessage T R P)
    (ur : up_core.attributes.header.UAttributesRef)
    (bytes : Slice U8) (p : Bytes) (w : Protobuf.WireMessage)
    (hrel : UAttributesRefRel ur w.attributes)
    (hbp : absBytes bytes = p) (hwp : w.payload = some p) (hle : bytes.length ≤ P.val) :
    (do
      let (r, u) ← up_core.attributes.owned.UAttributes.impl.copy_from_raw_ref self.attributes ur
      match r with
      | core.result.Result.Ok _ =>
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.payload_buf)
        let (o, s1) ← message.put_bytes s 0#usize bytes
        let b := core.option.Option.is_none o
        if b then
          let uc ← up_core.status.UStatusCode.impl.RESOURCE_EXHAUSTED
          let a := to_slice_mut_back s1
          ok (core.result.Result.Err uc, { self with attributes := u, payload_buf := a })
        else
          let i1 := Slice.len bytes
          let a := to_slice_mut_back s1
          ok (core.result.Result.Ok (),
            ({ attributes := u, payload_buf := a, payload_len := i1, has_payload := true } :
              codec.OwnedMessage T R P))
      | core.result.Result.Err error =>
        let uc ← up_core.attributes.UAttributesError.impl.to_status_code error
        ok (core.result.Result.Err uc, { self with attributes := u })) ⦃ r =>
      match r with
      | (.Ok _, out') => OwnedMessageRel out' w
      | (.Err e, out') => out' = self ∧ absCode e = 8 ∧
          (ownedCapsFit T R w.attributes = false ∨ ∃ p, w.payload = some p ∧ P.val < p.length) ⦄ := by
  step with uattributes_copy_from_raw_ref_spec self.attributes ur w.attributes hrel as ⟨rc, u, hrc⟩
  cases rc with
  | Err err =>
    obtain ⟨hu, hfail⟩ := hrc
    step with uattributes_error_to_status_code_spec err as ⟨uc, huc⟩
    have hcode8 : absCode uc = 8 := by rcases hfail with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact huc
    refine ⟨by cases self; simp only at hu; simp [hu], hcode8, Or.inl (owned_caps_false_of_copy_err hrel hfail)⟩
  | Ok _ =>
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    have hbuf_len : (Array.to_slice self.payload_buf).length = P.val := by
      simp [Array.to_slice, Slice.length]
    obtain ⟨⟨o1, s1⟩, hpb, hlen1, hwr1⟩ :=
      ok_of_spec (put_bytes_spec (Array.to_slice self.payload_buf) 0#usize bytes (by simp))
    rw [hpb, bind_ok]
    simp only [uncurry_apply_pair]
    have hfit : (0#usize).val + (absBytes bytes).length ≤ (Array.to_slice self.payload_buf).length := by
      rw [hbuf_len, absBytes_length]; simp; omega
    rw [ite_eq_left hfit] at hwr1
    obtain ⟨⟨n, hn, _⟩, hsp⟩ := hwr1
    simp only at hn; subst hn
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hs1_len : s1.val.length = P.val := by
      have : s1.length = P.val := hlen1.trans hbuf_len
      simpa [Slice.length] using this
    refine ⟨hrc, ?_, ?_⟩
    · simp only [Slice.len, Usize.ofNatCore_val_eq]; simpa [Slice.length] using hle
    · simp only [↓reduceIte, hwp]
      congr 1
      rw [← hbp]
      unfold Splice at hsp
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0, List.take_zero, List.nil_append, Nat.zero_add] at hsp
      have htake_eq : absArr (Array.from_slice self.payload_buf s1) = absBytes s1 := by
        simp only [absArr, absBytes]
        rw [Array.from_slice_val _ _ hs1_len]
      rw [htake_eq, hsp]
      have hmlen : (Slice.len bytes).val = (absBytes bytes).length := by
        simp [Slice.len, Slice.length]
      rw [hmlen, List.take_left]

/-- `OwnedMessage::copy_from_umessage` copies a borrowed `UMessage` atomically into fixed-capacity
storage, leaving `self` untouched on any capacity overflow (`RESOURCE_EXHAUSTED`). -/
theorem owned_message_copy_from_umessage_spec {T R P : Usize}
    (self : codec.OwnedMessage T R P)
    (msg : up_core.attributes.header.UMessage) (w : Protobuf.WireMessage)
    (h : UMessageRel msg w) :
    codec.OwnedMessage.impl.copy_from_umessage self msg ⦃ r =>
      match r with
      | (.Ok _, out') => OwnedMessageRel out' w
      | (.Err e, out') => out' = self ∧ absCode e = 8 ∧
          (ownedCapsFit T R w.attributes = false ∨ ∃ p, w.payload = some p ∧ P.val < p.length) ⦄ := by
  unfold codec.OwnedMessage.impl.copy_from_umessage
  cases hmp : msg.payload with
  | none =>
    have hwp : w.payload = none := by
      have := h.payload; rw [hmp] at this
      cases h' : w.payload with | none => rfl | some _ => rw [h'] at this; simp at this
    step with uattributes_ref_empty_spec as ⟨empty, hempty⟩
    cases hma : msg.attributes with
    | none =>
      have hwa : w.attributes = {} := by have := h.attributes; rwa [hma] at this
      exact copy_from_umessage_no_payload self empty w (by rw [hwa]; exact hempty) hwp
    | some ur =>
      have hrel : UAttributesRefRel ur w.attributes := by have := h.attributes; rwa [hma] at this
      exact copy_from_umessage_no_payload self ur w hrel hwp
  | some bytes =>
    cases hwp : w.payload with
    | none => have := h.payload; rw [hmp, hwp] at this; simp at this
    | some p =>
      have hbp : absBytes bytes = p := by
        have := h.payload; rw [hmp, hwp] at this; simpa using this
      by_cases hgt : bytes.length > P.val
      · have hgt' : Slice.len bytes > P := by scalar_tac
        simp only [hgt', ↓reduceIte]
        step with ustatuscode_resource_exhausted_spec as ⟨uc, _, huc⟩
        refine ⟨huc, Or.inr ⟨p, rfl, ?_⟩⟩
        rw [← hbp, absBytes_length]; exact hgt
      · have hle : bytes.length ≤ P.val := by omega
        have hng : ¬ Slice.len bytes > P := by scalar_tac
        simp only [hng, ↓reduceIte]
        step with uattributes_ref_empty_spec as ⟨empty, hempty⟩
        cases hma : msg.attributes with
        | none =>
          have hwa : w.attributes = {} := by have := h.attributes; rwa [hma] at this
          have hres := copy_from_umessage_with_payload self empty bytes p w (by rw [hwa]; exact hempty) hbp hwp hle
          rwa [hwp] at hres
        | some ur =>
          have hrel : UAttributesRefRel ur w.attributes := by have := h.attributes; rwa [hma] at this
          have hres := copy_from_umessage_with_payload self ur bytes p w hrel hbp hwp hle
          rwa [hwp] at hres

theorem owned_message_eq_spec {T R P : Usize}
    (o1 o2 : codec.OwnedMessage T R P) (w1 w2 : Protobuf.WireMessage)
    (h1 : OwnedMessageRel o1 w1) (h2 : OwnedMessageRel o2 w2) :
    codec.OwnedMessage.Insts.CoreCmpPartialEqOwnedMessage.eq o1 o2 ⦃ b =>
      b = decide (w1 = w2) ⦄ := by
  unfold codec.OwnedMessage.Insts.CoreCmpPartialEqOwnedMessage.eq
  step with uattributes_as_attributes_ref_spec o1.attributes w1.attributes h1.attributes as ⟨u1, hu1⟩
  step with uattributes_as_attributes_ref_spec o2.attributes w2.attributes h2.attributes as ⟨u2, hu2⟩
  step with attributes_ref_eq_spec u1 u2 w1.attributes w2.attributes hu1 hu2 as ⟨ba, hba⟩
  by_cases haeq : w1.attributes = w2.attributes
  · have hbt : ba = true := by rw [hba, decide_eq_true haeq]
    simp only [hbt, ↓reduceIte]
    step with owned_message_payload_spec o1 w1 h1 as ⟨p1, hp1⟩
    step with owned_message_payload_spec o2 w2 h2 as ⟨p2, hp2⟩
    step with opt_bytes_eq_spec p1 p2 as ⟨bp, hbp⟩
    rw [hbp, hp1, hp2]
    cases w1; cases w2
    simp only at haeq ⊢
    subst haeq
    simp only [Protobuf.WireMessage.mk.injEq, true_and]
  · have hbf : ba = false := by rw [hba, decide_eq_false haeq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hnw : w1 ≠ w2 := fun h => haeq (congrArg Protobuf.WireMessage.attributes h)
    simp [hnw]

/-! ## `ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>` -/

theorem protobuf_message_codec_clone_spec {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    codec.ProtobufMessageCodec.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  simp [codec.ProtobufMessageCodec.Insts.CoreCloneClone.clone]

theorem protobuf_message_codec_new_spec (T R P : Usize) (d : uri.UriDescriptor) :
    codec.ProtobufMessageCodec.impl.new T R P d ⦃ c => c.descriptor = d ⦄ := by
  simp [codec.ProtobufMessageCodec.impl.new]

theorem protobuf_message_codec_current_spec (T R P : Usize) :
    codec.ProtobufMessageCodec.impl.CURRENT T R P ⦃ c => absDesc c.descriptor = .current ⦄ := by
  unfold codec.ProtobufMessageCodec.impl.CURRENT
  simp [codec.ProtobufMessageCodec.impl.new, absDesc]

theorem protobuf_message_codec_packed_adapter_spec (T R P : Usize) :
    codec.ProtobufMessageCodec.impl.PACKED_ADAPTER T R P ⦃ c =>
      absDesc c.descriptor = .packedAdapter ⦄ := by
  unfold codec.ProtobufMessageCodec.impl.PACKED_ADAPTER
  simp [codec.ProtobufMessageCodec.impl.new, absDesc]

theorem protobuf_message_codec_descriptor_spec {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    codec.ProtobufMessageCodec.impl.descriptor c ⦃ d => d = c.descriptor ⦄ := by
  simp [codec.ProtobufMessageCodec.impl.descriptor]

theorem protobuf_message_codec_eq_spec {T R P : Usize}
    (a b : codec.ProtobufMessageCodec T R P) :
    codec.ProtobufMessageCodec.Insts.CoreCmpPartialEqProtobufMessageCodec.eq a b ⦃ r =>
      r = decide (absDesc a.descriptor = absDesc b.descriptor) ⦄ := by
  unfold codec.ProtobufMessageCodec.Insts.CoreCmpPartialEqProtobufMessageCodec.eq
  exact uri_descriptor_eq_spec a.descriptor b.descriptor

theorem protobuf_message_codec_wire_format_spec {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.wire_format c ⦃ id =>
      id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = UPProtocol.Wires.Protobuf.encodingId ⦄ := by
  simp [codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.wire_format,
    protobuf_wire_format_id_spec]

private theorem msg_encode_err_to_status_helper {w : Protobuf.WireMessage} {out : Slice U8}
    (err : message.EncodeError)
    (h8 : err = .OutputTooSmall → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length)
    (hne8 : err ≠ .OutputTooSmall → Protobuf.writeMessage? w = none) :
    ((do let uc ← message.EncodeError.impl.to_status_code err
         ok (core.result.Result.Err uc, out)) :
      Result ((core.result.Result Usize up_core.status.UStatusCode) × (Slice U8))) ⦃ r =>
      match r with
      | (.Ok _, _) => False
      | (.Err e, out') => out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (absCode e = 8 → ∀ bs, Protobuf.writeMessage? w = some bs → out.length < bs.length) ∧
          (absCode e ≠ 8 → Protobuf.writeMessage? w = none) ⦄ := by
  step with encodeerror_to_status_code_spec err as ⟨uc, huc⟩
  cases err with
  | OutputTooSmall =>
    simp only [encodeErrorStatusRaw] at huc
    exact ⟨Or.inr (Or.inl huc), fun _ => h8 rfl, fun hne => absurd huc hne⟩
  | MessageTooLong =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8
  | DetailTooLong _ =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8
  | InvalidDetail _ reason =>
    have hnone : Protobuf.writeMessage? w = none := hne8 (fun h => by cases h)
    cases reason <;> simp only [encodeErrorStatusRaw, decodeErrorStatusRaw] at huc
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inr (Or.inr huc), fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inr (Or.inl huc), fun _ bs hbs => ?_, fun hne => absurd huc hne⟩
      rw [hnone] at hbs; cases hbs
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
    · refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hnone⟩
      rw [huc] at hc8; cases hc8
  | InvalidUtf8 =>
    simp only [encodeErrorStatusRaw] at huc
    refine ⟨Or.inl huc, fun hc8 => ?_, fun _ => hne8 (fun h => by cases h)⟩
    rw [huc] at hc8; cases hc8

/-- `ProtobufMessageCodec::encode` writes canonical current-descriptor `Protobuf.writeMessage?`
atomically (rejecting `PackedAdapter` with `UNIMPLEMENTED`). -/
theorem protobuf_message_codec_encode_spec {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P)
    (msg : codec.OwnedMessage T R P)
    (w : Protobuf.WireMessage) (h : OwnedMessageRel msg w) (out : Slice U8) :
    codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.encode c msg out ⦃ r =>
      match absDesc c.descriptor with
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
        ∃ e, r = (.Err e, out) ∧ absCode e = 12 ⦄ := by
  unfold codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.encode
  cases hd : c.descriptor with
  | PackedAdapter =>
    simp only [absDesc]
    step with ustatuscode_unimplemented_spec as ⟨uc, _, huc⟩
    exact ⟨uc, rfl, huc⟩
  | Current =>
    simp only [absDesc]
    step with owned_message_as_umessage_spec msg w h as ⟨borrowed, hbor⟩
    obtain ⟨⟨r, out1⟩, henc, hr⟩ := ok_of_spec (encode_umessage_spec borrowed w hbor out)
    rw [henc, bind_ok]
    simp only [uncurry_apply_pair]
    cases r with
    | Ok n =>
      rw [WP.spec_ok]; exact hr
    | Err err =>
      obtain ⟨rfl, h8, hne8⟩ := hr
      dsimp only
      apply WP.spec_mono (msg_encode_err_to_status_helper err h8 hne8)
      rintro ⟨r0, out'⟩ hr0
      cases r0 with
      | Ok _ => exact absurd hr0 False.elim
      | Err _ => exact hr0

/-- `ProtobufMessageCodec::decode_into` decodes wire bytes under `c.descriptor` directly into
`out`, leaving `out` unchanged on every failure. -/
theorem protobuf_message_codec_decode_into_spec {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) (bytes : Slice U8)
    (out : codec.OwnedMessage T R P) :
    codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.decode_into c bytes out ⦃ r =>
      match r with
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
            ∃ p, w.payload = some p ∧ P.val < p.length) ⦄ := by
  unfold codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.decode_into
  have hag := umessageGD_agrees (absDesc c.descriptor) (absBytes bytes)
  step with read_message_fields_spec c.descriptor bytes as ⟨r1, acc, hr1⟩
  unfold umessageGD finalizeAttributesGD at hag ⊢
  rw [absBytes_length] at hag ⊢
  cases hgd : readMessageGD (absDesc c.descriptor) bytes.length ({}, none) (absBytes bytes) with
  | error e' =>
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Ok _ => exact absurd hr1.2.2 False.elim
    | Err err =>
      obtain ⟨hniu, hnal, herr⟩ := hr1
      step with decodeerror_to_status_code_spec err as ⟨uc, huc⟩
      refine ⟨?_, fun w hw => by cases hw⟩
      cases err with
      | Malformed => exact Or.inl huc
      | OutOfRange => exact Or.inr (Or.inr huc)
      | GroupDepthExceeded => exact Or.inr (Or.inl huc)
      | InvalidUuid => exact absurd rfl hniu
      | AuthorityTooLong => exact absurd rfl hnal
  | ok pair =>
    obtain ⟨wa, pay⟩ := pair
    rw [hgd] at hr1 hag
    simp only [Bind.bind, Except.bind] at hag ⊢
    cases r1 with
    | Err _ => exact absurd hr1.2.2 False.elim
    | Ok pspan =>
      dsimp only
      obtain ⟨_, _, hrel, hpay, hpb⟩ := hr1
      obtain ⟨_, hrp_call, pay_sl, rfl, hpay_sl⟩ :=
        ok_of_spec (resolve_span_spec bytes pspan hpb)
      rw [hrp_call, bind_ok]
      dsimp only
      rw [hpay] at hpay_sl
      cases pay_sl with
      | none =>
        have hwp : pay = none := by
          cases h' : pay with | none => rfl | some _ => rw [h'] at hpay_sl; simp at hpay_sl
        step with finalize_into_owned_attributes_spec c.descriptor bytes acc wa out.attributes hrel
          as ⟨rf, u, hrf⟩
        cases rf with
        | Err err =>
          obtain ⟨hu, hcode, hfail⟩ := hrf
          rw [WP.spec_ok]
          refine ⟨by cases out; simp only at hu; simp [hu], ?_, fun w hw => ?_⟩
          · rcases hcode with h3 | h8
            · exact Or.inl h3
            · exact Or.inr (Or.inl h8)
          · cases hfin : Protobuf.finalizeAttributes (absDesc c.descriptor) wa with
            | none => rw [hfin] at hw; simp [need] at hw
            | some a =>
              rw [hfin] at hw
              simp only [need, Except.pure, Except.ok.injEq] at hw
              subst hw
              rcases hfail a hfin with hf1 | hf2 | hf3
              · exact Or.inl hf1
              · exact Or.inr (Or.inl hf2)
              · exact Or.inr (Or.inr (Or.inl hf3))
        | Ok _ =>
          obtain ⟨a, hfin, hfit, hkind, hcaps, ho⟩ := hrf
          rw [hfin] at hag
          rw [WP.spec_ok]
          refine ⟨{ attributes := a, payload := none }, ?_, ?_, hfit, hkind, hcaps, rfl,
            ⟨ho, by simp, by simp⟩⟩
          · simp [hfin, need, Except.pure, hwp]
          · simpa [need, Pure.pure, Except.pure, hwp, Agrees] using hag
      | some p =>
        cases hwp : pay with
        | none => rw [hwp] at hpay_sl; simp at hpay_sl
        | some pbytes =>
          rw [hwp] at hpay_sl
          simp only [Option.map_some, Option.some.injEq] at hpay_sl
          by_cases hgt : p.length > P.val
          · have hgt' : Slice.len p > P := by scalar_tac
            simp only [hgt', ↓reduceIte]
            step with ustatuscode_resource_exhausted_spec as ⟨uc, _, huc⟩
            refine ⟨Or.inr (Or.inl huc), fun w hw => ?_⟩
            cases hfin : Protobuf.finalizeAttributes (absDesc c.descriptor) wa with
            | none => rw [hfin] at hw; simp [need] at hw
            | some a =>
              rw [hfin] at hw
              simp only [need, Except.pure, Except.ok.injEq] at hw
              subst hw
              refine Or.inr (Or.inr (Or.inr ⟨pbytes, rfl, ?_⟩))
              rw [← hpay_sl, absBytes_length]; exact hgt
          · have hle : p.length ≤ P.val := by omega
            have hng : ¬ Slice.len p > P := by scalar_tac
            simp only [hng, ↓reduceIte]
            step with finalize_into_owned_attributes_spec c.descriptor bytes acc wa out.attributes hrel
              as ⟨rf, u, hrf⟩
            cases rf with
            | Err err =>
              obtain ⟨hu, hcode, hfail⟩ := hrf
              rw [WP.spec_ok]
              refine ⟨by cases out; simp only at hu; simp [hu], ?_, fun w hw => ?_⟩
              · rcases hcode with h3 | h8
                · exact Or.inl h3
                · exact Or.inr (Or.inl h8)
              · cases hfin : Protobuf.finalizeAttributes (absDesc c.descriptor) wa with
                | none => rw [hfin] at hw; simp [need] at hw
                | some a =>
                  rw [hfin] at hw
                  simp only [need, Except.pure, Except.ok.injEq] at hw
                  subst hw
                  rcases hfail a hfin with hf1 | hf2 | hf3
                  · exact Or.inl hf1
                  · exact Or.inr (Or.inl hf2)
                  · exact Or.inr (Or.inr (Or.inl hf3))
            | Ok _ =>
              obtain ⟨a, hfin, hfit, hkind, hcaps, ho⟩ := hrf
              rw [hfin] at hag
              simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
              have hbuf_len : (Array.to_slice out.payload_buf).length = P.val := by
                simp [Array.to_slice, Slice.length]
              obtain ⟨⟨o1, s1⟩, hpb, hlen1, hwr1⟩ :=
                ok_of_spec (put_bytes_spec (Array.to_slice out.payload_buf) 0#usize p (by simp))
              rw [hpb, bind_ok]
              simp only [uncurry_apply_pair]
              have hfitp : (0#usize).val + (absBytes p).length ≤ (Array.to_slice out.payload_buf).length := by
                rw [hbuf_len, absBytes_length]; simp; omega
              rw [ite_eq_left hfitp] at hwr1
              obtain ⟨⟨n, hn, _⟩, hsp⟩ := hwr1
              simp only at hn; subst hn
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              have hs1_len : s1.val.length = P.val := by
                have : s1.length = P.val := hlen1.trans hbuf_len
                simpa [Slice.length] using this
              refine ⟨{ attributes := a, payload := some pbytes }, ?_, ?_, hfit, hkind, hcaps, ?_,
                ⟨ho, ?_, ?_⟩⟩
              · simp [hfin, need, Except.pure]
              · simpa [need, Pure.pure, Except.pure, hwp, Agrees] using hag
              · simp only [Option.all_some, decide_eq_true_eq, ← hpay_sl, absBytes_length]; exact hle
              · simp only [Slice.len, Usize.ofNatCore_val_eq]; simpa [Slice.length] using hle
              · simp only [↓reduceIte]
                congr 1
                rw [← hpay_sl]
                unfold Splice at hsp
                have h0 : (0#usize).val = 0 := rfl
                simp only [h0, List.take_zero, List.nil_append, Nat.zero_add] at hsp
                have htake_eq : absArr (Array.from_slice out.payload_buf s1) = absBytes s1 := by
                  simp only [absArr, absBytes]
                  rw [Array.from_slice_val _ _ hs1_len]
                rw [htake_eq, hsp]
                have hmlen : (Slice.len p).val = (absBytes p).length := by
                  simp [Slice.len, Slice.length]
                rw [hmlen, List.take_left]

end UpWireProtobufCore
