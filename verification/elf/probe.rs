// SPDX-License-Identifier: Apache-2.0
//! Linked C2 and C3 audit probe. Opaque status inputs exercise byte and text access,
//! slot collection, decoded equality and iteration alongside both public encoders.
//! Bounds apply to the paths retained in this image.

use core::hint::black_box;
use up_core::UStatus;
use up_wire_protobuf_core::{
    decode_status, decode_uuid, encode_status, encode_uuid, skip, tag, varint, DecodedStatus,
};

#[no_mangle]
pub fn audit_varint(n: u64, s: &[u8]) {
    let _ = black_box(varint::write_varint(n));
    let _ = black_box(varint::read_varint(s));
    let _ = black_box(varint::read_varint_at_most_five_bytes(s));
    let _ = black_box(varint::read_length_delimited(s));
    if let Err(e) = black_box(varint::read_uint32(s)) {
        let _ = black_box(e.clone());
    }
}

#[no_mangle]
pub fn audit_tag(n: u64, code: u8, s: &[u8]) {
    let _ = black_box(tag::is_valid_field_key(n));
    let _ = black_box(tag::WireTag::new(n as u32, code));
    let _ = black_box(tag::WireTag::from_raw_key(n));
    if let Some((key, _)) = black_box(tag::read_tag(s)) {
        let _ = black_box(key.clone());
        let _ = black_box(key.field_number());
        let _ = black_box(key.wire_type());
        let _ = black_box(key.raw_key());
    }
    if let Some(kind) = black_box(tag::WireType::from_raw(code)) {
        let _ = black_box(kind.clone().as_raw());
    }
}

#[no_mangle]
pub fn audit_skip(field: u32, code: u8, s: &[u8]) {
    let _ = black_box(skip::skip_group(field, s));
    if let Err(e) = black_box(skip::skip_field(field, code, s)) {
        let _ = black_box(e.clone());
    }
}

#[no_mangle]
pub fn audit_uuid(s: &[u8], out: &mut [u8]) {
    match black_box(decode_uuid(s)) {
        Ok(id) => {
            if let Err(e) = black_box(encode_uuid(&id, out)) {
                let _ = black_box(e.clone());
            }
        }
        Err(e) => {
            let _ = black_box(e.clone());
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn uvh_decoded_message(view: &DecodedStatus<'_>) {
    let text: Option<&str> = black_box(view).message();
    let _ = black_box(text);
}

#[no_mangle]
#[inline(never)]
pub fn uvh_decoded_to_status<'a>(view: DecodedStatus<'a>, slots: &mut [&'a [u8]]) {
    let converted = black_box(black_box(view).to_status(black_box(slots)));
    if let Some(status) = converted {
        let _ = black_box(status.message());
        let _ = black_box(status.details());
        for detail in status.details() {
            let _ = black_box(*detail);
        }
    }
}

#[no_mangle]
#[inline(never)]
pub fn uvh_decoded_eq(left: &DecodedStatus<'_>, right: &DecodedStatus<'_>) {
    let _ = black_box(*black_box(left) == *black_box(right));
}
#[no_mangle]
pub fn audit_status_decode(s: &[u8]) {
    match black_box(decode_status(s)) {
        Ok(view) => {
            let view = black_box(view.clone());
            let _ = black_box(view.code());
            let _ = black_box(view.message_bytes());
            let _ = black_box(view.detail_count());
            for detail in black_box(view.details()) {
                let _ = black_box(detail);
            }
            uvh_decoded_message(&view);
            let mut one: [&[u8]; 1] = [b"sentinel"];
            uvh_decoded_to_status(view, &mut one);
            let _ = black_box(one);
            uvh_decoded_to_status(view, &mut []);
            let twin = black_box([0x12, 0x01, 0x78, 0x1a, 0x00]);
            let other = black_box([0x12, 0x01, 0x79, 0x1a, 0x00]);
            if let Ok(equal) = black_box(decode_status(black_box(&twin))) {
                uvh_decoded_eq(&view, &equal);
            }
            if let Ok(different) = black_box(decode_status(black_box(&other))) {
                uvh_decoded_eq(&view, &different);
            }
        }
        Err(e) => {
            let _ = black_box(e.clone());
        }
    }
}

#[no_mangle]
pub fn audit_status_encode(raw: i32, text: Option<&str>, details: &[&[u8]], out: &mut [u8]) {
    let status = UStatus::with_details(up_core::UStatusCode::from_raw(raw), text, details);
    if let Err(e) = black_box(encode_status(black_box(&status), out)) {
        let _ = black_box(e.clone());
    }
}

/// Entry driven by the harness runtime; `black_box` keeps every probe live.
pub fn uvh_audit_entry() {
    let s: &[u8] = black_box(&[0x96, 0x01, 0x08, 0x2a, 0x0c]);
    audit_varint(black_box(150), s);
    audit_tag(black_box(8), black_box(2), s);
    audit_skip(black_box(1), black_box(2), s);
    let mut out = [0u8; 32];
    audit_uuid(s, black_box(&mut out));
    audit_status_decode(s);
    let present = black_box([0x12, 0x01, 0x78, 0x1a, 0x00]);
    audit_status_decode(black_box(&present));
    let details = [s];
    audit_status_encode(black_box(-1), black_box(Some("m")), black_box(&details), black_box(&mut out));
}
