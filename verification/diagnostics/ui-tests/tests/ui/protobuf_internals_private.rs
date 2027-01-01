// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::attributes::AttrFields;
use up_wire_protobuf_core::codec::PROTOBUF_WIRE_FORMAT_ID;
use up_wire_protobuf_core::message::put_bytes;
use up_wire_protobuf_core::status::read_code;
use up_wire_protobuf_core::uri::UriFields;
use up_wire_protobuf_core::uuid::read_uuid_into;

fn main() {
    let _ = PROTOBUF_WIRE_FORMAT_ID;
    let _: Option<AttrFields> = None;
    let _: Option<UriFields> = None;
    let mut buf = [0u8; 4];
    let _ = put_bytes(&mut buf, 0, &[]);
    let _ = read_code(0, &[], 0);
    let _ = read_uuid_into(&[], 0, 0);
}
