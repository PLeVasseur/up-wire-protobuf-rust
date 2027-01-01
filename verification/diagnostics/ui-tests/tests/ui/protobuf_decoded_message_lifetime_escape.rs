// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::{decode_umessage, UriDescriptor};

fn message_outlives_input() {
    let escaped = {
        let input = *b"\x12\x02hi";
        decode_umessage(UriDescriptor::Current, &input).unwrap()
    };
    let _ = escaped.payload();
}

fn payload_outlives_input() {
    let escaped = {
        let input = *b"\x12\x02hi";
        decode_umessage(UriDescriptor::Current, &input)
            .unwrap()
            .payload()
    };
    let _ = escaped;
}

fn mutate_input_while_payload_live() {
    let mut input = *b"\x12\x02hi";
    let msg = decode_umessage(UriDescriptor::Current, &input).unwrap();
    let payload = msg.payload();
    input[2] = b'X';
    let _ = (payload, input);
}

fn as_umessage_outlives_decoded() {
    let input = *b"\x12\x02hi";
    let escaped = {
        let msg = decode_umessage(UriDescriptor::Current, &input).unwrap();
        msg.as_umessage().unwrap()
    };
    let _ = escaped.payload;
}

fn main() {
    message_outlives_input();
    payload_outlives_input();
    mutate_input_while_payload_live();
    as_umessage_outlives_decoded();
}
