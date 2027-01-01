// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::{decode_uattributes, UriDescriptor};

fn attributes_outlives_input() {
    let escaped = {
        let input = *b"\x52\x03tok";
        decode_uattributes(UriDescriptor::Current, &input).unwrap()
    };
    let _ = escaped.token();
}

fn token_outlives_input() {
    let escaped = {
        let input = *b"\x52\x03tok";
        decode_uattributes(UriDescriptor::Current, &input)
            .unwrap()
            .token()
    };
    let _ = escaped;
}

fn mutate_input_while_token_live() {
    let mut input = *b"\x52\x03tok";
    let view = decode_uattributes(UriDescriptor::Current, &input).unwrap();
    let token = view.token();
    input[2] = b'X';
    let _ = (token, input);
}

fn mutate_input_while_traceparent_live() {
    let mut input = *b"\x5a\x02tp";
    let view = decode_uattributes(UriDescriptor::Current, &input).unwrap();
    let traceparent = view.traceparent();
    input[2] = b'X';
    let _ = (traceparent, input);
}

fn as_attributes_ref_outlives_decoded() {
    let input = *b"\x52\x03tok";
    let escaped = {
        let view = decode_uattributes(UriDescriptor::Current, &input).unwrap();
        view.as_attributes_ref().unwrap()
    };
    let _ = escaped.token;
}

fn main() {
    attributes_outlives_input();
    token_outlives_input();
    mutate_input_while_token_live();
    mutate_input_while_traceparent_live();
    as_attributes_ref_outlives_decoded();
}
