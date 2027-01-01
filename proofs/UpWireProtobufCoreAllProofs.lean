-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Headline
import UpWireProtobufCore.Witness

/-!
# Release Leaf Umbrella — `UpWireProtobufCoreAllProofs`

Combines `UpWireProtobufCore.Headline` (direct semantic refinement theorems for every extracted
function in `up-wire-protobuf-core` against live `up-spec-lean4` `v0.12.1`
`UPProtocol.Spec.Basics.{UUID,UStatus,UUri,UAttributes}` and `UPProtocol.Spec.Wires.Protobuf`) and
`UpWireProtobufCore.Witness` (concrete non-vacuity witnesses for every headline theorem).
-/

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpWireProtobufContract.lean` directly from `UpWireProtobufCore.Headline`, without
importing `UpWireProtobufContract` or introducing any `sorry` into `UpWireProtobufCoreAllProofs`. -/
namespace UpWireProtobufContract

open Aeneas Aeneas.Std Result
open UPProtocol.Basics UPProtocol.Wires
open UPProtocol.Wires.Protobuf (readVar readU64 readBlock keyValid maxField varint little takeWord
  int32Bytes attributesRepresentable)
open UpWireProtobufCore
open UpWireProtobufCore.Messages (Agrees anyValidGD statusGD writeStatusGD Decoded need)

section VarintTagSkip

theorem read_varint_refines (bs : Slice U8) :
    ∃ o, varint.read_varint bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readU64 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.read_varint_refines bs

theorem read_canonical_varint_refines (bs : Slice U8) :
    ∃ o, varint.read_canonical_varint bs = ok o ∧
      (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
        (readU64 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length) ∧
      ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧
        p.2.val = (varint 10 p.1.val).length) :=
  UpWireProtobufCore.Headline.read_canonical_varint_refines bs

theorem read_varint_at_most_five_bytes_refines (bs : Slice U8) :
    ∃ o, varint.read_varint_at_most_five_bytes bs = ok o ∧ (o.map (fun p => (p.1.val, (absBytes bs).drop p.2.val)) =
      readVar 5 (absBytes bs) ∧ ∀ p ∈ o, 0 < p.2.val ∧ p.2.val ≤ bs.length ∧ p.1.val < 2 ^ 35) :=
  UpWireProtobufCore.Headline.read_varint_at_most_five_bytes_refines bs

theorem write_varint_refines (v : U64) :
    ∃ r, varint.write_varint v = ok r ∧ ((r.1.val.take r.2.val).map (fun x => UInt8.ofNat x.val) =
      varint 10 v.val ∧ (∀ x ∈ r.1.val.drop r.2.val, x.val = 0) ∧
      1 ≤ r.2.val ∧ r.2.val ≤ 10 ∧ r.2.val = (varint 10 v.val).length) :=
  UpWireProtobufCore.Headline.write_varint_refines v

theorem read_uint32_refines (bs : Slice U8) :
    ∃ r, varint.read_uint32 bs = ok r ∧ (uint32Result (absBytes bs) r = (readVar 5 (absBytes bs)).map
        (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) → 0 < n.val ∧ n.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.read_uint32_refines bs

theorem read_canonical_uint32_refines (bs : Slice U8) :
    ∃ r, varint.read_canonical_uint32 bs = ok r ∧
      (uint32Result (absBytes bs) r =
        ((readVar 5 (absBytes bs)).filter (fun q =>
          (absBytes bs).length - q.2.length = (varint 10 q.1).length)).map
          (fun p => if p.1 < 2 ^ 32 then some p else none) ∧
      ∀ v n, r = .Ok (v, n) →
        0 < n.val ∧ n.val ≤ bs.length ∧ n.val = (varint 10 v.val).length) :=
  UpWireProtobufCore.Headline.read_canonical_uint32_refines bs

theorem read_length_delimited_refines (bs : Slice U8) :
    ∃ o, varint.read_length_delimited bs = ok o ∧ (o.map (fun p => (((absBytes bs).drop p.1.val).take p.2.val,
        ((absBytes bs).drop p.1.val).drop p.2.val)) = readBlock (absBytes bs) ∧
      ∀ p ∈ o, 0 < p.1.val ∧ p.1.val + p.2.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.read_length_delimited_refines bs

theorem read_tag_refines (bs : Slice U8) :
    ∃ o, tag.read_tag bs = ok o ∧ (o.map (fun p => (p.1.field_num.val * 8 + p.1.kind.val, (absBytes bs).drop p.2.val)) =
        (readVar 5 (absBytes bs)).filter (fun q => keyValid q.1) ∧
      ∀ p ∈ o, p.1.kind.val < 8 ∧ 1 ≤ p.1.field_num.val ∧ p.1.field_num.val ≤ maxField ∧
        p.1.raw.val = p.1.field_num.val * 8 + p.1.kind.val ∧
        0 < p.2.val ∧ p.2.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.read_tag_refines bs

theorem skip_field_refines (field : U32) (wt : U8) (bs : Slice U8) :
    ∃ r, skip.skip_field field wt bs = ok r ∧
      (scanResult (absBytes bs) r = GD1.skipFieldValue field.val wt.val (absBytes bs) ∧
      (if wt.val = 3 ∧ GD1.fits bs.length [field.val] (absBytes bs) = false
       then r = .Err .GroupDepthExceeded
       else scanResult (absBytes bs) r =
         (Protobuf.skipFieldValue field.val wt.val (absBytes bs)).map GD1.Scan.remainder) ∧
      ∀ p, r = .Ok p → p.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.skip_field_refines field wt bs

theorem skip_group_refines (field : U32) (bs : Slice U8) :
    ∃ r, skip.skip_group field bs = ok r ∧ (scanResult (absBytes bs) r =
        GD1.skipGroups bs.length [field.val] (absBytes bs) ∧
      (if GD1.fits bs.length [field.val] (absBytes bs)
       then scanResult (absBytes bs) r =
         (Protobuf.skipGroups bs.length [field.val] (absBytes bs)).map GD1.Scan.remainder
       else r = .Err .GroupDepthExceeded) ∧
      ∀ p, r = .Ok p → 0 < p.val ∧ p.val ≤ bs.length) :=
  UpWireProtobufCore.Headline.skip_group_refines field bs

end VarintTagSkip

section Uuid

theorem encode_uuid_refines (id : up_core.uuid.UUID) (out : Slice U8) :
    ∃ r, uuid.encode_uuid id out = ok r ∧
      (match r with
       | (.Ok n, out') => n.val = (Protobuf.uuid (absUuid id)).length ∧
           (Protobuf.uuid (absUuid id)).length ≤ out.length ∧ out'.length = out.length ∧
           Splice out out' 0 (Protobuf.uuid (absUuid id))
       | (.Err e, out') => e = .OutputTooSmall ∧ out' = out ∧
           out.length < (Protobuf.uuid (absUuid id)).length) :=
  UpWireProtobufCore.Headline.encode_uuid_refines id out

theorem decode_uuid_refines (bs : Slice U8) :
    ∃ r, uuid.decode_uuid bs = ok r ∧
      (uuidRes r = GD1.uuid? (absBytes bs) ∧ r ≠ .Err .OutOfRange ∧ r ≠ .Err .InvalidUuid ∧
      r ≠ .Err .AuthorityTooLong ∧
      (∀ u, r = .Ok u → Protobuf.uuid? (absBytes bs) = some (absUuid u)) ∧
      (r = .Err .Malformed → Protobuf.uuid? (absBytes bs) = none)) :=
  UpWireProtobufCore.Headline.decode_uuid_refines bs

theorem decode_uprotocol_uuid_refines (bs : Slice U8) :
    ∃ r, uuid.decode_uprotocol_uuid bs = ok r ∧
      ((∀ u, r = .Ok u → Protobuf.uuid? (absBytes bs) = some (absUuid u) ∧ (absUuid u).isV7 = true) ∧
      (r = .Err .InvalidUuid → ∃ u, Protobuf.uuid? (absBytes bs) = some u ∧ u.isV7 = false) ∧
      (r = .Err .Malformed → Protobuf.uuid? (absBytes bs) = none) ∧
      (r = .Err .GroupDepthExceeded → GD1.uuid? (absBytes bs) = some none) ∧
      r ≠ .Err .OutOfRange ∧ r ≠ .Err .AuthorityTooLong) :=
  UpWireProtobufCore.Headline.decode_uprotocol_uuid_refines bs

end Uuid

section Status

theorem encode_status_refines (value : up_core.status.UStatus) (t : Option String)
    (ht : value.developer_message.map absBytes = t.map (fun s => s.toUTF8.toList))
    (out : Slice U8) :
    ∃ r, status.encode_status value out = ok r ∧
      AtomicOut (specStatus value.status_code t value.detail_payloads.val) out r :=
  UpWireProtobufCore.Headline.encode_status_refines value t ht out

theorem decode_status_refines (bs : Slice U8) :
    ∃ r, status.decode_status bs = ok r ∧
      (StatusOut bs r (statusGD (absBytes bs)) ∧
      Agrees (statusGD (absBytes bs)) (Protobuf.status? (absBytes bs))) :=
  UpWireProtobufCore.Headline.decode_status_refines bs

theorem decodedstatus_message_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ o, status.DecodedStatus.impl.message v = ok o ∧
      o.map absBytes = s.message.map (fun t => t.toUTF8.toList) :=
  UpWireProtobufCore.Headline.decodedstatus_message_refines v s h

theorem statusdetails_next_item_refines (d : status.StatusDetails) (s : UStatus) (k : Nat)
    (hc : CursorRel d.input s k d.offset.val) (hn : k + d.remaining.val = s.details.length) :
    ∃ r, status.StatusDetails.impl.next_item d = ok r ∧
      (match r.1 with
       | none => k = s.details.length ∧ r.2 = d
       | some item => s.details[k]? = some (absBytes item) ∧
           r.2.input = d.input ∧ CursorRel r.2.input s (k + 1) r.2.offset.val ∧
           r.2.remaining.val = d.remaining.val - 1) :=
  UpWireProtobufCore.Headline.statusdetails_next_item_refines d s k hc hn

theorem details_all_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s) :
    ∃ ds, (do let d ← status.DecodedStatus.impl.details v
              drainDetails d.remaining.val d) = ok ds ∧ ds.map absBytes = s.details :=
  UpWireProtobufCore.Headline.details_all_refines v s h

theorem decodedstatus_to_status_refines (v : status.DecodedStatus) (s : UStatus) (h : ViewRel v s)
    (slots : Slice (Slice U8)) :
    ∃ r, status.DecodedStatus.impl.to_status v slots = ok r ∧
      (if s.details.length ≤ slots.length then
        ∃ u, r.1 = some u ∧ absCode u.status_code = s.code ∧
          u.developer_message.map absBytes = s.message.map (fun t => t.toUTF8.toList) ∧
          u.detail_payloads.val.map absBytes = s.details ∧
          r.2.length = slots.length
       else r.1 = none ∧ r.2 = slots) :=
  UpWireProtobufCore.Headline.decodedstatus_to_status_refines v s h slots

theorem decodedstatus_eq_refines (v1 v2 : status.DecodedStatus) (s1 s2 : UStatus)
    (h1 : ViewRel v1 s1) (h2 : ViewRel v2 s2) :
    ∃ b, status.DecodedStatus.Insts.CoreCmpPartialEqDecodedStatus.eq v1 v2 = ok b ∧
      b = decide (s1 = s2) :=
  UpWireProtobufCore.Headline.decodedstatus_eq_refines v1 v2 s1 s2 h1 h2

end Status

section UUri

theorem encode_uuri_refines (u : up_core.uri.UUri) (s : UUri) (h : UUriRel u s) (out : Slice U8) :
    ∃ r, uri.encode_uuri u out = ok r ∧
      (match r with
       | (.Ok n, out') =>
           n.val = (Protobuf.uri s).length ∧ (Protobuf.uri s).length ≤ out.length ∧
           out'.length = out.length ∧ Splice out out' 0 (Protobuf.uri s)
       | (.Err e, out') =>
           e = .OutputTooSmall ∧ out' = out ∧ out.length < (Protobuf.uri s).length) :=
  UpWireProtobufCore.Headline.encode_uuri_refines u s h out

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
  UpWireProtobufCore.Headline.decode_uuri_refines d bs

theorem is_known_numeric_field_refines (d : uri.UriDescriptor) (field : U32) :
    ∃ b, uri.UriDescriptor.impl.is_known_numeric_field d field = ok b ∧
      b = Protobuf.knownUriNumeric (some (absDesc d)) field.val :=
  UpWireProtobufCore.Headline.is_known_numeric_field_refines d field

theorem numeric_limit_refines (d : uri.UriDescriptor) (field : U32) :
    ∃ lim, uri.UriDescriptor.impl.numeric_limit d field = ok lim ∧
      lim.val = Protobuf.limit (absDesc d) (field.val * 8) :=
  UpWireProtobufCore.Headline.numeric_limit_refines d field

theorem protobuf_uuri_codec_current_refines :
    ∃ c, codec.ProtobufUUriCodec.impl.CURRENT = ok c ∧
      (absDesc c.descriptor = .current ∧
       ∀ bs : Bytes, Protobuf.uri? (absDesc c.descriptor) bs = Protobuf.uri? .current bs) :=
  UpWireProtobufCore.Headline.protobuf_uuri_codec_current_refines

theorem protobuf_uuri_codec_packed_adapter_refines :
    ∃ c, codec.ProtobufUUriCodec.impl.PACKED_ADAPTER = ok c ∧
      (absDesc c.descriptor = .packedAdapter ∧
       ∀ bs : Bytes, Protobuf.uri? (absDesc c.descriptor) bs = Protobuf.uri? .packedAdapter bs) :=
  UpWireProtobufCore.Headline.protobuf_uuri_codec_packed_adapter_refines

end UUri

section UAttributes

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
  UpWireProtobufCore.Headline.encode_uattributes_refines v a h out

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
  UpWireProtobufCore.Headline.decode_uattributes_refines d bs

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
  UpWireProtobufCore.Headline.decode_uattributes_into_refines d bytes out

theorem decoded_attributes_as_attributes_ref_refines (d : attributes.DecodedAttributes)
    (a : Protobuf.DecodedAttributes) (h : DecodedAttributesRel d a) :
    ∃ r, attributes.DecodedAttributes.impl.as_attributes_ref d = ok r ∧
      (match r with
       | .Ok view => UAttributesRefRel view a ∧ UPProtocol.Basics.kind? a.kind = some (absOptKind view.kind)
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? a.kind = none) :=
  UpWireProtobufCore.Headline.decoded_attributes_as_attributes_ref_refines d a h

theorem decoded_attributes_eq_refines (d1 d2 : attributes.DecodedAttributes)
    (a1 a2 : Protobuf.DecodedAttributes)
    (h1 : DecodedAttributesRel d1 a1) (h2 : DecodedAttributesRel d2 a2) :
    ∃ b, attributes.DecodedAttributes.Insts.CoreCmpPartialEqDecodedAttributes.eq d1 d2 = ok b ∧
      b = decide (a1 = a2) :=
  UpWireProtobufCore.Headline.decoded_attributes_eq_refines d1 d2 a1 a2 h1 h2

end UAttributes

section UMessage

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
  UpWireProtobufCore.Headline.encode_umessage_refines m w h out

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
  UpWireProtobufCore.Headline.decode_umessage_refines d bs

theorem decoded_message_as_umessage_refines (m : attributes.DecodedMessage)
    (w : Protobuf.WireMessage) (h : DecodedMessageRel m w) :
    ∃ r, attributes.DecodedMessage.impl.as_umessage m = ok r ∧
      (match r with
       | .Ok um => (∃ view, um.attributes = some view ∧ UAttributesRefRel view w.attributes) ∧
           um.payload.map absBytes = w.payload
       | .Err e => e = .UnknownMessageType ∧ UPProtocol.Basics.kind? w.attributes.kind = none) :=
  UpWireProtobufCore.Headline.decoded_message_as_umessage_refines m w h

theorem decoded_message_eq_refines (m1 m2 : attributes.DecodedMessage)
    (w1 w2 : Protobuf.WireMessage)
    (h1 : DecodedMessageRel m1 w1) (h2 : DecodedMessageRel m2 w2) :
    ∃ b, attributes.DecodedMessage.Insts.CoreCmpPartialEqDecodedMessage.eq m1 m2 = ok b ∧
      b = decide (w1 = w2) :=
  UpWireProtobufCore.Headline.decoded_message_eq_refines m1 m2 w1 w2 h1 h2

theorem owned_message_copy_from_umessage_refines {T R P : Usize}
    (self : codec.OwnedMessage T R P)
    (msg : up_core.attributes.header.UMessage) (w : Protobuf.WireMessage)
    (h : UMessageRel msg w) :
    ∃ r, codec.OwnedMessage.impl.copy_from_umessage self msg = ok r ∧
      (match r with
       | (.Ok _, out') => OwnedMessageRel out' w
       | (.Err e, out') => out' = self ∧ absCode e = 8 ∧
           (ownedCapsFit T R w.attributes = false ∨ ∃ p, w.payload = some p ∧ P.val < p.length)) :=
  UpWireProtobufCore.Headline.owned_message_copy_from_umessage_refines self msg w h

end UMessage

section WireCodecFraming

theorem protobuf_wire_format_id_refines :
    codec.PROTOBUF_WIRE_FORMAT_ID.val = Protobuf.encodingId :=
  UpWireProtobufCore.Headline.protobuf_wire_format_id_refines

theorem protobuf_uuid_codec_wire_format_refines (c : codec.ProtobufUuidCodec) :
    ∃ id, codec.ProtobufUuidCodec.Insts.Up_coreWireWireCodecUUID.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  UpWireProtobufCore.Headline.protobuf_uuid_codec_wire_format_refines c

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
  UpWireProtobufCore.Headline.protobuf_uuid_codec_encode_refines c msg out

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
  UpWireProtobufCore.Headline.protobuf_uuid_codec_decode_into_refines c bytes out

theorem protobuf_status_codec_wire_format_refines {CAP : Usize} (c : codec.ProtobufStatusCodec CAP) :
    ∃ id, codec.ProtobufStatusCodec.Insts.Up_coreWireWireCodecOwnedStatus.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  UpWireProtobufCore.Headline.protobuf_status_codec_wire_format_refines c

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
  UpWireProtobufCore.Headline.protobuf_status_codec_encode_refines c msg s h out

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
  UpWireProtobufCore.Headline.protobuf_status_codec_decode_into_refines c bytes out

theorem protobuf_uuri_codec_wire_format_refines (c : codec.ProtobufUUriCodec) :
    ∃ id, codec.ProtobufUUriCodec.Insts.Up_coreWireWireCodecUUri.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  UpWireProtobufCore.Headline.protobuf_uuri_codec_wire_format_refines c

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
  UpWireProtobufCore.Headline.protobuf_uuri_codec_encode_refines c msg s h out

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
  UpWireProtobufCore.Headline.protobuf_uuri_codec_decode_into_refines c bytes out

theorem protobuf_attributes_codec_wire_format_refines {T R : Usize}
    (c : codec.ProtobufAttributesCodec T R) :
    ∃ id, codec.ProtobufAttributesCodec.Insts.Up_coreWireWireCodecUAttributes.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  UpWireProtobufCore.Headline.protobuf_attributes_codec_wire_format_refines c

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
  UpWireProtobufCore.Headline.protobuf_attributes_codec_encode_refines c msg a h out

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
  UpWireProtobufCore.Headline.protobuf_attributes_codec_decode_into_refines c bytes out

theorem protobuf_message_codec_wire_format_refines {T R P : Usize}
    (c : codec.ProtobufMessageCodec T R P) :
    ∃ id, codec.ProtobufMessageCodec.Insts.Up_coreWireWireCodecOwnedMessage.wire_format c = ok id ∧
      (id = codec.PROTOBUF_WIRE_FORMAT_ID ∧ id.val = Protobuf.encodingId) :=
  UpWireProtobufCore.Headline.protobuf_message_codec_wire_format_refines c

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
  UpWireProtobufCore.Headline.protobuf_message_codec_encode_refines c msg w h out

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
  UpWireProtobufCore.Headline.protobuf_message_codec_decode_into_refines c bytes out

end WireCodecFraming

end UpWireProtobufContract
