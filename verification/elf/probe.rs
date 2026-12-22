// SPDX-License-Identifier: Apache-2.0
//! check-target-elf probe for up-wire-protobuf-core C2: opaque inputs keep every public
//! operation of `varint`, `tag` and `skip` in the linked image.

use core::hint::black_box;
use up_wire_protobuf_core::{skip, tag, varint};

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

/// Entry driven by the harness runtime; `black_box` keeps every probe live.
pub fn uvh_audit_entry() {
    let s: &[u8] = black_box(&[0x96, 0x01, 0x08, 0x2a, 0x0c]);
    audit_varint(black_box(150), s);
    audit_tag(black_box(8), black_box(2), s);
    audit_skip(black_box(1), black_box(2), s);
}
