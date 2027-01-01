// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::decode_status;

fn status_outlives_input() {
    let escaped = {
        let input = [0x08, 0x05];
        decode_status(&input).unwrap()
    };
    let _ = escaped.code();
}

fn status_details_outlives_input() {
    let mut escaped = {
        let input = *b"\x08\x05\x1a\x03\x0a\x01x";
        decode_status(&input).unwrap().details()
    };
    let _ = escaped.next_item();
}

fn mutate_input_while_message_live() {
    let mut input = [0x12, 0x01, b'm'];
    let text = decode_status(&input).unwrap().message();
    input[2] = 0xff;
    let _ = (text, input);
}

fn mutate_input_while_detail_live() {
    let mut input = *b"\x1a\x03\x0a\x01x";
    let mut details = decode_status(&input).unwrap().details();
    let item = details.next_item();
    input[4] = b'y';
    let _ = (item, input);
}

fn to_status_outlives_slots() {
    let view = decode_status(b"\x08\x05\x1a\x03\x0a\x01x").unwrap();
    let escaped = {
        let mut slots = [&[][..]; 2];
        view.to_status(&mut slots).unwrap()
    };
    let _ = escaped.details();
}

fn main() {
    status_outlives_input();
    status_details_outlives_input();
    mutate_input_while_message_live();
    mutate_input_while_detail_live();
    to_status_outlives_slots();
}
