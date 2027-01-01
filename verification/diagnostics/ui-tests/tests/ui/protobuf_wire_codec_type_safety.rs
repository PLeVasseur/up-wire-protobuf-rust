// SPDX-License-Identifier: Apache-2.0
use up_core::wire::{decode_framed, encode_framed, WireCodec};
use up_core::{NoEnvelope, UAttributes, UCode, UStatus, UUri, UUID};
use up_wire_protobuf_core::{
    decode_uattributes, decode_umessage, OwnedMessage, OwnedStatus, ProtobufAttributesCodec,
    ProtobufMessageCodec, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec,
    UriDescriptor, WireTag,
};

fn encode_with_codec<C: WireCodec>(codec: &C, msg: &C::Message, out: &mut [u8]) {
    let _ = encode_framed(codec, &NoEnvelope, msg, out);
}

fn decode_with_codec<C: WireCodec>(codec: &C, frame: &[u8], out: &mut C::Message) {
    let _ = decode_framed(codec, &NoEnvelope, frame, out);
}

fn main() {
    let mut frame = [0u8; 64];

    // Const-generic capacity mismatches on WireCodec framing.
    let status_codec16 = ProtobufStatusCodec::<16>;
    let mut status32 = OwnedStatus::<32>::EMPTY;
    encode_with_codec(&status_codec16, &status32, &mut frame);
    decode_with_codec(&status_codec16, &frame, &mut status32);

    let attrs_codec = ProtobufAttributesCodec::<8, 16>::CURRENT;
    let attrs_wide_tok = UAttributes::<16, 16>::EMPTY;
    let mut attrs_wide_trace = UAttributes::<8, 32>::EMPTY;
    encode_with_codec(&attrs_codec, &attrs_wide_tok, &mut frame);
    decode_with_codec(&attrs_codec, &frame, &mut attrs_wide_trace);

    let msg_codec = ProtobufMessageCodec::<8, 16, 32>::CURRENT;
    let mut msg_wide_payload = OwnedMessage::<8, 16, 64>::EMPTY;
    encode_with_codec(&msg_codec, &msg_wide_payload, &mut frame);
    decode_with_codec(&msg_codec, &frame, &mut msg_wide_payload);

    // Cross-message and borrowed-view mismatches on WireCodec framing.
    let uuid = UUID::NIL;
    let uuri = UUri::any();
    let borrowed_status = UStatus::with_message(UCode::Ok, "ok");
    let decoded_attrs = decode_uattributes(UriDescriptor::Current, &[]).unwrap();
    let decoded_msg = decode_umessage(UriDescriptor::Current, &[]).unwrap();
    encode_with_codec(&ProtobufUuidCodec, &uuri, &mut frame);
    encode_with_codec(&ProtobufUUriCodec::CURRENT, &uuid, &mut frame);
    encode_with_codec(&status_codec16, &borrowed_status, &mut frame);
    encode_with_codec(&attrs_codec, &decoded_attrs, &mut frame);
    encode_with_codec(&msg_codec, &decoded_msg, &mut frame);

    // Non-WireCodec types rejected by up_core::WireCodec bound.
    let tag = WireTag::new(1, 0).unwrap();
    encode_with_codec(&UriDescriptor::Current, &uuri, &mut frame);
    encode_with_codec(&tag, &uuid, &mut frame);
}
