-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.UuidEncode
import UpWireProtobufCore.StatusEncode

/-!
# `up_core::WireCodec` implementations (`codec.rs`)

Covers `PROTOBUF_WIRE_FORMAT_ID` (`UPProtocol.Wires.Protobuf.encodingId = 2`),
`ProtobufUuidCodec` (fail-closed RFC 9562 UUIDv7 enforcement on encode and decode),
`OwnedStatus<MSG_CAP>`, and `ProtobufStatusCodec<MSG_CAP>` (atomic detail-free status framing).
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires UPProtocol.Wires.Protobuf
open UpWireProtobufCore.Messages

namespace UpWireProtobufCore

/-! ## Wire format identifier -/

theorem protobuf_wire_format_id_spec :
    codec.PROTOBUF_WIRE_FORMAT_ID.val = UPProtocol.Wires.Protobuf.encodingId := by
  unfold codec.PROTOBUF_WIRE_FORMAT_ID UPProtocol.Wires.Protobuf.encodingId
  decide

/-! ## `ProtobufUuidCodec` -/

theorem protobuf_uuid_codec_eq_spec (a b : codec.ProtobufUuidCodec) :
    codec.ProtobufUuidCodec.Insts.CoreCmpPartialEqProtobufUuidCodec.eq a b ⦃ r =>
      r = decide (a = b) ⦄ := by
  cases a; cases b
  simp [codec.ProtobufUuidCodec.Insts.CoreCmpPartialEqProtobufUuidCodec.eq]

theorem protobuf_uuid_codec_wire_format_spec (c : codec.ProtobufUuidCodec) :
    codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.wire_format c ⦃ id =>
      id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = UPProtocol.Wires.Protobuf.encodingId ⦄ := by
  simp [codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.wire_format,
    protobuf_wire_format_id_spec]

/-- `ProtobufUuidCodec::encode` rejects non-UUIDv7 values fail-closed (`INVALID_ARGUMENT`, leaving
`out` unchanged), and otherwise delegates atomically to `encode_uuid`. -/
theorem protobuf_uuid_codec_encode_spec (c : codec.ProtobufUuidCodec)
    (msg : up_core.uuid.UUID) (out : Slice U8) :
    codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.encode c msg out ⦃ r =>
      if (absUuid msg).isV7 = true then
        match r with
        | (.Ok n, out') => n.val = (Protobuf.uuid (absUuid msg)).length ∧
            (Protobuf.uuid (absUuid msg)).length ≤ out.length ∧
            out'.length = out.length ∧ Splice out out' 0 (Protobuf.uuid (absUuid msg))
        | (.Err e, out') => absCode e = 8 ∧ out' = out ∧
            out.length < (Protobuf.uuid (absUuid msg)).length
      else
        ∃ e, r = (.Err e, out) ∧ absCode e = 3 ⦄ := by
  unfold codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.encode
  step with uuid_is_uprotocol_spec msg as ⟨b, hb⟩
  by_cases hv7 : (absUuid msg).isV7 = true
  · have hbt : b = true := by rw [hb, hv7]
    simp only [hbt, ↓reduceIte, hv7]
    obtain ⟨⟨r, out1⟩, henc, hr⟩ := ok_of_spec (encode_uuid_spec msg out)
    rw [henc]
    simp only [bind_ok, uncurry_apply_pair]
    cases r with
    | Ok n =>
      simp only [WP.spec_ok]
      exact hr
    | Err e =>
      obtain ⟨rfl, rfl, hlt⟩ := hr
      step with encodeerror_to_status_code_spec .OutputTooSmall as ⟨uc, huc⟩
      exact ⟨huc, hlt⟩
  · have hbf : b = false := by rw [hb]; cases h : (absUuid msg).isV7 <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hv7]
    step with ustatuscode_invalid_argument_spec as ⟨uc, _, huc⟩
    exact ⟨uc, rfl, huc⟩

/-- `ProtobufUuidCodec::decode_into` writes the decoded UUID into `out` iff the wire bytes decode
to a valid RFC 9562 UUIDv7; on any refusal `out` is left unchanged. -/
theorem protobuf_uuid_codec_decode_into_spec (c : codec.ProtobufUuidCodec)
    (bytes : Slice U8) (out : up_core.uuid.UUID) :
    codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.decode_into c bytes out ⦃ r =>
      match r with
      | (.Ok _, decoded) =>
          Protobuf.uuid? (absBytes bytes) = some (absUuid decoded) ∧
          (absUuid decoded).isV7 = true
      | (.Err e, out') =>
          out' = out ∧
          (absCode e = 3 ∨ absCode e = 8) ∧
          (∀ u, Protobuf.uuid? (absBytes bytes) = some u → u.isV7 = false ∨
            GD1.uuid? (absBytes bytes) = some none) ⦄ := by
  unfold codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.decode_into
  step with decode_uprotocol_uuid_spec bytes as ⟨r0, hok, hinv, hmal, hdep, hne, hnal⟩
  cases r0 with
  | Ok id =>
    simp only [WP.spec_ok]
    exact hok id rfl
  | Err err =>
    simp only
    step with decodeerror_to_status_code_spec err as ⟨uc, huc⟩
    cases err with
    | Malformed =>
      refine ⟨Or.inl huc, fun u hu => ?_⟩
      rw [hmal rfl] at hu; cases hu
    | OutOfRange => exact absurd rfl hne
    | GroupDepthExceeded =>
      exact ⟨Or.inr huc, fun _ _ => Or.inr (hdep rfl)⟩
    | InvalidUuid =>
      refine ⟨Or.inl huc, fun u hu => ?_⟩
      obtain ⟨u', hu', hfv⟩ := hinv rfl
      rw [hu'] at hu
      cases Option.some.inj hu
      exact Or.inl hfv
    | AuthorityTooLong => exact absurd rfl hnal

/-! ## `OwnedStatus<MSG_CAP>` -/

/-- Well-formedness invariant of an `OwnedStatus<MSG_CAP>` representing a detail-free `UStatus`. -/
structure OwnedStatusRel {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus) : Prop where
  code : absCode o.code = s.code
  details_empty : s.details = []
  bounds : o.message_len.val ≤ CAP.val
  msg : (if o.has_message then some ((absArr o.message_buf).take o.message_len.val) else none) =
      s.message.map (fun t => t.toUTF8.toList)

theorem owned_status_clone_spec {CAP : Usize} (o : codec.OwnedStatus CAP) :
    codec.OwnedStatus.Insts.CoreCloneClone.clone o ⦃ r => r = o ⦄ := by
  simp [codec.OwnedStatus.Insts.CoreCloneClone.clone]

theorem owned_status_from_code_spec (CAP : Usize) (c : up_core.status.UStatusCode) :
    codec.OwnedStatus.impl.from_code CAP c ⦃ o =>
      OwnedStatusRel o { code := absCode c, message := none, details := [] } ⦄ := by
  unfold codec.OwnedStatus.impl.from_code
  simp only [WP.spec_ok]
  exact ⟨rfl, rfl, by simp, by simp⟩

theorem owned_status_empty_spec (CAP : Usize) :
    codec.OwnedStatus.impl.EMPTY CAP ⦃ o =>
      OwnedStatusRel o { code := 0, message := none, details := [] } ⦄ := by
  unfold codec.OwnedStatus.impl.EMPTY
  step with ustatuscode_ok_spec as ⟨uc, _, huc⟩
  apply WP.spec_mono (owned_status_from_code_spec CAP uc)
  intro o ho
  simpa [huc] using ho

theorem owned_status_code_spec {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    codec.OwnedStatus.impl.code o ⦃ c => c = o.code ∧ absCode c = s.code ⦄ := by
  simp [codec.OwnedStatus.impl.code, h.code]

theorem owned_status_message_bytes_spec {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    codec.OwnedStatus.impl.message_bytes o ⦃ m =>
      m.map absBytes = s.message.map (fun t => t.toUTF8.toList) ⦄ := by
  unfold codec.OwnedStatus.impl.message_bytes
  have hm := h.msg
  cases hhas : o.has_message
  · simp only [hhas, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] at hm ⊢
    simpa using hm
  · simp only [hhas, ↓reduceIte, lift, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get] at hm ⊢
    have hle : o.message_len.val ≤ (Array.to_slice o.message_buf).val.length := by
      have := h.bounds
      simp only [Array.to_slice, Slice.from_val]
      have hbl : o.message_buf.val.length = CAP.val := by simp
      omega
    simp only [hle, ↓reduceIte, WP.spec_ok, Option.map_some]
    rw [← hm]
    simp only [absBytes, absArr, Array.to_slice, Slice.from_val, List.slice, List.drop_zero,
      Nat.sub_zero, List.map_take]

theorem owned_status_message_spec {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    codec.OwnedStatus.impl.message o ⦃ m =>
      m.map absBytes = s.message.map (fun t => t.toUTF8.toList) ⦄ := by
  unfold codec.OwnedStatus.impl.message
  step with owned_status_message_bytes_spec o s h as ⟨m, hm⟩
  cases m with
  | none => simp only [WP.spec_ok]; exact hm
  | some utf8 =>
    cases hsm : s.message with
    | none => rw [hsm] at hm; simp at hm
    | some text =>
      rw [hsm] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      simp only [core.str.converts.from_utf8]
      have hba : (⟨(utf8.val.map fun b => UInt8.ofNat b.val).toArray⟩ : ByteArray) =
          toByteArray text.toUTF8.toList := by
        change toByteArray (absBytes utf8) = toByteArray text.toUTF8.toList
        rw [hm]
      rw [hba, fromUTF8?_toUTF8_toList]
      simp only [bind_ok, WP.spec_ok]
      exact congrArg some hm

theorem owned_status_as_status_spec {CAP : Usize} (o : codec.OwnedStatus CAP) (s : UStatus)
    (h : OwnedStatusRel o s) :
    codec.OwnedStatus.impl.as_status o ⦃ u =>
      absCode u.status_code = s.code ∧
      u.developer_message.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
      u.detail_payloads.val = [] ⦄ := by
  unfold codec.OwnedStatus.impl.as_status
  step with owned_status_message_spec o s h as ⟨m, hm⟩
  simp only [lift, bind_ok]
  step with ustatus_with_details_spec o.code m _ as ⟨u, hc, hm', hd⟩
  exact ⟨by rw [hc, h.code], by rw [hm', hm], by rw [hd]; rfl⟩

theorem owned_status_with_message_spec (CAP : Usize) (c : up_core.status.UStatusCode)
    (text : Option Str) (t : Option String)
    (ht : text.map absBytes = t.map (fun s => s.toUTF8.toList)) :
    codec.OwnedStatus.impl.with_message CAP c text ⦃ r =>
      match r with
      | .Ok o => OwnedStatusRel o { code := absCode c, message := t, details := [] }
      | .Err e => absCode e = 8 ∧
          ∃ s, t = some s ∧ CAP.val < s.toUTF8.toList.length ⦄ := by
  unfold codec.OwnedStatus.impl.with_message
  obtain ⟨owned, hfc, howned⟩ := ok_of_spec (owned_status_from_code_spec CAP c)
  rw [hfc]
  simp only [bind_ok]
  cases text with
  | none =>
    cases t with
    | none => dsimp only; rw [WP.spec_ok]; exact howned
    | some _ => cases ht
  | some msg =>
    cases t with
    | none => cases ht
    | some s =>
      simp only [Option.map_some] at ht
      have ht := Option.some.inj ht
      dsimp only
      obtain ⟨bytes, hbs, hbytes⟩ := ok_of_spec (str_as_bytes_spec msg)
      rw [hbs]
      simp only [bind_ok]
      have ht_bytes : absBytes bytes = s.toUTF8.toList := by rw [hbytes]; exact ht
      by_cases hgt : bytes.length > CAP.val
      · have hgt' : Slice.len bytes > CAP := by scalar_tac
        simp only [hgt', ↓reduceIte]
        step with ustatuscode_resource_exhausted_spec as ⟨uc, _, huc⟩
        refine ⟨huc, s, rfl, ?_⟩
        rw [← ht_bytes, absBytes_length]; exact hgt
      · have hle : bytes.length ≤ CAP.val := by omega
        have hng : ¬ Slice.len bytes > CAP := by scalar_tac
        simp only [hng, ↓reduceIte, lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        have hbuf_len : (Array.to_slice owned.message_buf).length = CAP.val := by
          simp [Array.to_slice, Slice.length]
        obtain ⟨⟨o1, s1⟩, hpb, hlen1, hwr1⟩ :=
          ok_of_spec (put_bytes_spec (Array.to_slice owned.message_buf) 0#usize bytes (by simp))
        rw [hpb]
        simp only [bind_ok, uncurry_apply_pair]
        have hfit : (0#usize).val + (absBytes bytes).length ≤ (Array.to_slice owned.message_buf).length := by
          rw [hbuf_len, absBytes_length]; simp; omega
        rw [ite_eq_left hfit] at hwr1
        obtain ⟨⟨n, hn, _⟩, hsp⟩ := hwr1
        simp only at hn
        subst hn
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          WP.spec_ok]
        have hs1_len : s1.val.length = CAP.val := by
          have : s1.length = CAP.val := hlen1.trans hbuf_len
          simpa [Slice.length] using this
        refine ⟨howned.code, rfl, ?_, ?_⟩
        · simp only [Slice.len, Usize.ofNatCore_val_eq]; simpa [Slice.length] using hle
        · simp only [↓reduceIte, Option.map_some, Option.some.injEq]
          rw [← ht_bytes]
          unfold Splice at hsp
          have h0 : (0#usize).val = 0 := rfl
          simp only [h0, List.take_zero, List.nil_append, Nat.zero_add] at hsp
          have htake_eq : absArr (Array.from_slice owned.message_buf s1) = absBytes s1 := by
            simp only [absArr, absBytes]
            rw [Array.from_slice_val _ _ hs1_len]
          rw [htake_eq, hsp]
          have hmlen : (Slice.len bytes).val = (absBytes bytes).length := by
            simp [Slice.len, Slice.length]
          rw [hmlen, List.take_left]

theorem owned_status_eq_spec {CAP : Usize} (o1 o2 : codec.OwnedStatus CAP) (s1 s2 : UStatus)
    (h1 : OwnedStatusRel o1 s1) (h2 : OwnedStatusRel o2 s2) :
    codec.OwnedStatus.Insts.CoreCmpPartialEqOwnedStatus.eq o1 o2 ⦃ b =>
      b = decide (s1 = s2) ⦄ := by
  unfold codec.OwnedStatus.Insts.CoreCmpPartialEqOwnedStatus.eq
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    up_core.status.UStatusCode.Insts.CoreCmpPartialEqUStatusCode.eq]
  have hcode_iff : o1.code.raw = o2.code.raw ↔ s1.code = s2.code := by
    rw [← h1.code, ← h2.code]
    constructor
    · intro h; simp [absCode, h]
    · intro h
      have hi := congrArg Int32.toInt h
      have hi1 : (absCode o1.code).toInt = o1.code.raw.val := by
        unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
      have hi2 : (absCode o2.code).toInt = o2.code.raw.val := by
        unfold absCode; apply Int32.toInt_ofInt_of_le <;> scalar_tac
      rw [hi1, hi2] at hi
      exact IScalar.eq_of_val_eq hi
  by_cases hceq : s1.code = s2.code
  · have hrc : o1.code.raw = o2.code.raw := hcode_iff.mpr hceq
    simp [hrc]
    have hhas_iff : o1.has_message = o2.has_message ↔ s1.message.isSome = s2.message.isSome := by
      have hm1 := h1.msg; have hm2 := h2.msg
      cases h1b : o1.has_message <;> cases h2b : o2.has_message <;>
        cases hm1' : s1.message <;> cases hm2' : s2.message <;> simp_all
    by_cases hhas : o1.has_message = o2.has_message
    · simp only [hhas, ↓reduceIte]
      step with owned_status_message_bytes_spec o1 s1 h1 as ⟨m1, hm1⟩
      step with owned_status_message_bytes_spec o2 s2 h2 as ⟨m2, hm2⟩
      cases m1 with
      | none =>
        cases m2 with
        | none =>
          have hmeq : s1.message = s2.message := by
            cases hm1' : s1.message <;> cases hm2' : s2.message <;> simp_all
          simp only [WP.spec_ok]
          cases s1; cases s2
          simp only at hceq hmeq
          have hd1 := h1.details_empty; have hd2 := h2.details_empty
          simp only at hd1 hd2
          subst hceq; subst hmeq; simp [hd1, hd2]
        | some _ =>
          have hne : s1.message ≠ s2.message := by
            cases hm1' : s1.message <;> cases hm2' : s2.message <;> simp_all
          have hns : s1 ≠ s2 := fun h => hne (congrArg UStatus.message h)
          simp [hns]
      | some a =>
        cases m2 with
        | none =>
          have hne : s1.message ≠ s2.message := by
            cases hm1' : s1.message <;> cases hm2' : s2.message <;> simp_all
          have hns : s1 ≠ s2 := fun h => hne (congrArg UStatus.message h)
          simp [hns]
        | some b =>
          step with bytes_eq_spec a b as ⟨r, hr⟩
          rw [hr]
          cases hm1' : s1.message with
          | none => rw [hm1'] at hm1; simp at hm1
          | some t1 =>
            cases hm2' : s2.message with
            | none => rw [hm2'] at hm2; simp at hm2
            | some t2 =>
              rw [hm1'] at hm1; rw [hm2'] at hm2
              simp only [Option.map_some, Option.some.injEq] at hm1 hm2
              have hteq : absBytes a = absBytes b ↔ t1 = t2 := by
                rw [hm1, hm2]
                constructor
                · intro heq
                  change t1.toUTF8.toList = t2.toUTF8.toList at heq
                  have ht1 := fromUTF8?_toUTF8_toList t1
                  have ht2 := fromUTF8?_toUTF8_toList t2
                  rw [heq] at ht1; rw [ht1] at ht2; exact Option.some.inj ht2
                · intro heq; rw [heq]
              cases s1; cases s2
              simp only at hceq hm1' hm2'
              have hd1 := h1.details_empty; have hd2 := h2.details_empty
              simp only at hd1 hd2
              subst hceq; subst hm1'; subst hm2'; subst hd1; subst hd2
              simp only [decide_eq_decide]
              constructor
              · intro heq; rw [hteq.mp heq]
              · intro heq; cases heq; exact hteq.mpr rfl
    · have hne_msg : s1.message ≠ s2.message := by
        intro heq; apply hhas; exact hhas_iff.mpr (by rw [heq])
      have hns : s1 ≠ s2 := fun h => hne_msg (congrArg UStatus.message h)
      simp [hhas, hns]
  · have hne : o1.code.raw ≠ o2.code.raw := fun h => hceq (hcode_iff.mp h)
    have hns : s1 ≠ s2 := fun h => hceq (congrArg UStatus.code h)
    simp [hne, hns]

/-! ## `ProtobufStatusCodec<MSG_CAP>` -/

theorem protobuf_status_codec_eq_spec {CAP : Usize} (a b : codec.ProtobufStatusCodec CAP) :
    codec.ProtobufStatusCodec.Insts.CoreCmpPartialEqProtobufStatusCodec.eq a b ⦃ r =>
      r = decide (a = b) ⦄ := by
  cases a; cases b
  simp [codec.ProtobufStatusCodec.Insts.CoreCmpPartialEqProtobufStatusCodec.eq]

theorem protobuf_status_codec_wire_format_spec {CAP : Usize} (c : codec.ProtobufStatusCodec CAP) :
    codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.wire_format c ⦃ id =>
      id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = UPProtocol.Wires.Protobuf.encodingId ⦄ := by
  simp [codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.wire_format,
    protobuf_wire_format_id_spec]

/-- `ProtobufStatusCodec::encode` writes the exact `Protobuf.writeStatus?` encoding of the owned
status atomically, or leaves `out` unchanged on refusal. -/
theorem protobuf_status_codec_encode_spec {CAP : Usize} (c : codec.ProtobufStatusCodec CAP)
    (msg : codec.OwnedStatus CAP) (s : UStatus) (h : OwnedStatusRel msg s) (out : Slice U8) :
    codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.encode c msg out ⦃ r =>
      match r with
      | (.Ok n, out') => ∃ bs, writeStatusGD s = some bs ∧ writeStatus? s = some bs ∧
          n.val = bs.length ∧ out'.length = out.length ∧ Splice out out' 0 bs
      | (.Err e, out') => out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (absCode e = 8 → ∀ bs, writeStatusGD s = some bs → out.length < bs.length) ∧
          (absCode e ≠ 8 → writeStatusGD s = none) ⦄ := by
  unfold codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.encode
  step with owned_status_as_status_spec msg s h as ⟨borrowed, hc, hm, hd⟩
  have hspec_eq : specStatus borrowed.status_code s.message borrowed.detail_payloads.val = s := by
    cases s with | mk sc sm sd =>
    simp only [specStatus] at *
    have hde := h.details_empty
    simp only at hde hc
    simp [hc, hd, hde]
  obtain ⟨⟨r, out1⟩, henc, hr⟩ := ok_of_spec (encode_status_spec borrowed s.message hm out)
  rw [henc]
  simp only [bind_ok, uncurry_apply_pair]
  rw [hspec_eq] at hr
  cases r with
  | Ok n =>
    simp only [WP.spec_ok]
    exact hr
  | Err err =>
    obtain ⟨rfl, h8, hne8⟩ := hr
    simp only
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
      have hnone : writeStatusGD s = none := hne8 (fun h => by cases h)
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

/-- `ProtobufStatusCodec::decode_into` decodes detail-free statuses fitting within `MSG_CAP` into
`out`, and fails closed leaving `out` unchanged on malformed input, details, or message overflow. -/
theorem protobuf_status_codec_decode_into_spec {CAP : Usize} (c : codec.ProtobufStatusCodec CAP)
    (bytes : Slice U8) (out : codec.OwnedStatus CAP) :
    codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.decode_into c bytes out ⦃ r =>
      match r with
      | (.Ok _, out') => ∃ s, statusGD (absBytes bytes) = .ok s ∧
          Protobuf.status? (absBytes bytes) = some s ∧ OwnedStatusRel out' s
      | (.Err e, out') => out' = out ∧
          (absCode e = 3 ∨ absCode e = 8 ∨ absCode e = 11) ∧
          (∀ s, statusGD (absBytes bytes) = .ok s →
            s.details ≠ [] ∨ ∃ t, s.message = some t ∧ CAP.val < t.toUTF8.toList.length) ⦄ := by
  unfold codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.decode_into
  step with decode_status_spec bytes as ⟨r0, hr0⟩
  cases hgd : statusGD (absBytes bytes) with
  | error e' =>
    rw [hgd] at hr0
    cases r0 with
    | Ok ds => simp [StatusOut] at hr0
    | Err err =>
      simp only
      step with decodeerror_to_status_code_spec err as ⟨uc, huc⟩
      refine ⟨?_, fun s hs => by cases hs⟩
      cases err <;> simp [decodeErrorStatusRaw] at huc <;> simp [huc]
  | ok s =>
    rw [hgd] at hr0
    cases r0 with
    | Err err => simp [StatusOut] at hr0
    | Ok ds =>
      obtain ⟨_, hview⟩ := hr0
      have hfrozen : Protobuf.status? (absBytes bytes) = some s := by
        have ha := statusGD_agrees (absBytes bytes)
        rw [hgd] at ha; exact ha
      step with view_detail_count_spec ds s hview as ⟨cnt, hcnt⟩
      by_cases hdet : cnt.val > 0
      · have hgt : cnt > 0#usize := by scalar_tac
        simp only [hgt, ↓reduceIte]
        step with ustatuscode_resource_exhausted_spec as ⟨uc, _, huc⟩
        refine ⟨Or.inr (Or.inl huc), fun s' hs' => ?_⟩
        cases Except.ok.inj hs'
        exact Or.inl (fun hnil => by rw [hnil] at hcnt; simp at hcnt; omega)
      · have hng : ¬ cnt > 0#usize := by scalar_tac
        have hnil : s.details = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hng, ↓reduceIte]
        step with view_message_bytes_spec ds s hview as ⟨om, hom⟩
        cases om with
        | none =>
          have hmn : s.message = none := by cases hm' : s.message <;> simp_all
          simp only
          step with view_code_spec ds s hview as ⟨uc, huc⟩
          exact ⟨s, rfl, hfrozen, huc, hnil, by simp, by simp [hmn]⟩
        | some msg_bytes =>
          cases hsm : s.message with
          | none => rw [hsm] at hom; simp at hom
          | some t =>
            rw [hsm] at hom
            simp only [Option.map_some, Option.some.injEq] at hom
            by_cases hgt : msg_bytes.length > CAP.val
            · have hgt' : Slice.len msg_bytes > CAP := by scalar_tac
              simp only [hgt', ↓reduceIte]
              step with ustatuscode_resource_exhausted_spec as ⟨uc, _, huc⟩
              refine ⟨Or.inr (Or.inl huc), fun s' hs' => ?_⟩
              cases Except.ok.inj hs'
              refine Or.inr ⟨t, hsm, ?_⟩
              rw [← hom, absBytes_length]; exact hgt
            · have hle : msg_bytes.length ≤ CAP.val := by omega
              have hng' : ¬ Slice.len msg_bytes > CAP := by scalar_tac
              simp only [hng', ↓reduceIte, lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
              have hbuf_len : (Array.to_slice out.message_buf).length = CAP.val := by
                simp [Array.to_slice, Slice.length]
              obtain ⟨⟨o1, s1⟩, hpb, hlen1, hwr1⟩ :=
                ok_of_spec (put_bytes_spec (Array.to_slice out.message_buf) 0#usize msg_bytes (by simp))
              rw [hpb]
              simp only [bind_ok, uncurry_apply_pair]
              have hfit : (0#usize).val + (absBytes msg_bytes).length ≤ (Array.to_slice out.message_buf).length := by
                rw [hbuf_len, absBytes_length]; simp; omega
              rw [ite_eq_left hfit] at hwr1
              obtain ⟨⟨n, hn, _⟩, hsp⟩ := hwr1
              simp only at hn
              subst hn
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              step with view_code_spec ds s hview as ⟨uc, huc⟩
              have hs1_len : s1.val.length = CAP.val := by
                have : s1.length = CAP.val := hlen1.trans hbuf_len
                simpa [Slice.length] using this
              refine ⟨s, rfl, hfrozen, huc, hnil, ?_, ?_⟩
              · simp only [Slice.len, Usize.ofNatCore_val_eq]; simpa [Slice.length] using hle
              · simp only [↓reduceIte, hsm, Option.map_some, Option.some.injEq]
                rw [← hom]
                unfold Splice at hsp
                have h0 : (0#usize).val = 0 := rfl
                simp only [h0, List.take_zero, List.nil_append, Nat.zero_add] at hsp
                have htake_eq : absArr (Array.from_slice out.message_buf s1) = absBytes s1 := by
                  simp only [absArr, absBytes]
                  rw [Array.from_slice_val _ _ hs1_len]
                rw [htake_eq, hsp]
                have hmlen : (Slice.len msg_bytes).val = (absBytes msg_bytes).length := by
                  simp [Slice.len, Slice.length]
                rw [hmlen, List.take_left]

end UpWireProtobufCore
