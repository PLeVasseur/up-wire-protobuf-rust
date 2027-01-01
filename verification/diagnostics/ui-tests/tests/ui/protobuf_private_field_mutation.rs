// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::{
    decode_status, decode_uattributes, decode_umessage, OwnedMessage, OwnedStatus,
    ProtobufAttributesCodec, ProtobufMessageCodec, ProtobufUUriCodec, UriDescriptor, WireTag,
};

fn mutate_private_invariants() {
    let mut tag = WireTag::new(1, 0).unwrap();
    tag.field_num = 0;
    tag.kind = 7;
    tag.raw = 0;

    let mut status = decode_status(&[]).unwrap();
    status.input = &[0xff];

    let mut details = status.details();
    details.offset = 1;
    details.remaining = 99;

    let mut attrs = decode_uattributes(UriDescriptor::Current, &[]).unwrap();
    attrs.kind_raw = 99;
    attrs.token = Some(&[0xff]);

    let mut msg = decode_umessage(UriDescriptor::Current, &[]).unwrap();
    msg.payload = Some(&[1, 2, 3]);

    let mut owned_status = OwnedStatus::<16>::EMPTY;
    owned_status.message_len = 17;
    owned_status.has_message = true;

    let mut owned_msg = OwnedMessage::<8, 8, 16>::EMPTY;
    owned_msg.payload_len = 17;
    owned_msg.has_payload = true;

    let mut uuri_codec = ProtobufUUriCodec::CURRENT;
    uuri_codec.descriptor = UriDescriptor::PackedAdapter;

    let mut attrs_codec = ProtobufAttributesCodec::<8, 8>::CURRENT;
    attrs_codec.descriptor = UriDescriptor::PackedAdapter;

    let mut msg_codec = ProtobufMessageCodec::<8, 8, 16>::CURRENT;
    msg_codec.descriptor = UriDescriptor::PackedAdapter;
}

fn main() {
    mutate_private_invariants();
}
