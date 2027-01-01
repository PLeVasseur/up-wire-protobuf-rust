// SPDX-License-Identifier: Apache-2.0
use up_core::{UAttributes, UStatusCode};
use up_wire_protobuf_core::{
    decode_status, decode_uattributes, DecodedAttributes, DecodedMessage, DecodedStatus,
    OwnedMessage, OwnedStatus, ProtobufAttributesCodec, ProtobufMessageCodec, ProtobufUUriCodec,
    StatusDetails, UriDescriptor, WireTag,
};

fn forge_all() {
    let status = decode_status(&[]).unwrap();
    let attrs = decode_uattributes(UriDescriptor::Current, &[]).unwrap();

    let _bad_tag = WireTag {
        field_num: 0,
        kind: 255,
        raw: 0,
    };
    let _bad_status = DecodedStatus {
        input: &[0xff],
        ..status
    };
    let _bad_details = StatusDetails {
        input: &[],
        offset: 0,
        remaining: 1,
    };
    let _bad_attrs = DecodedAttributes {
        id: None,
        kind_raw: 99,
        source: None,
        sink: None,
        priority: 0,
        ttl: 0,
        permission_level: None,
        commstatus: None,
        request_id: None,
        token: Some(&[0xff]),
        traceparent: None,
        encoding: None,
    };
    let _bad_msg = DecodedMessage {
        attributes: attrs,
        payload: Some(&[1, 2, 3]),
    };
    let _bad_owned_status = OwnedStatus::<16> {
        code: UStatusCode::OK,
        message_buf: [0; 16],
        message_len: 17,
        has_message: true,
    };
    let _bad_owned_msg = OwnedMessage::<8, 8, 16> {
        attributes: UAttributes::EMPTY,
        payload_buf: [0; 16],
        payload_len: 17,
        has_payload: true,
    };
    let _bad_uuri_codec = ProtobufUUriCodec {
        descriptor: UriDescriptor::Current,
    };
    let _bad_attrs_codec = ProtobufAttributesCodec::<8, 8> {
        descriptor: UriDescriptor::Current,
    };
    let _bad_msg_codec = ProtobufMessageCodec::<8, 8, 16> {
        descriptor: UriDescriptor::Current,
    };
}

fn main() {
    forge_all();
}
