// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-wire-protobuf-core C2: the slice's tests/wire.rs and doctest vectors plus
//! exhaustive small-domain sweeps of varint, tag and skip, ported to a no_std check callback
//! (`check(name, ok)`). Executed only under emulation (QEMU_EMULATED_ONLY).
use core::hint::black_box;
use up_wire_protobuf_core::skip::{skip_field, skip_group, GroupStackLimit, MAX_GROUP_DEPTH};
use up_wire_protobuf_core::tag::{is_valid_field_key, read_tag, WireTag, WireType};
use up_wire_protobuf_core::varint::{
    read_length_delimited, read_uint32, read_varint, read_varint_at_most_five_bytes, write_varint,
    VarintError,
};

fn ok(r: Result<usize, GroupStackLimit>, n: usize) -> bool {
    matches!(r, Ok(m) if m == n)
}
fn malformed(r: Result<usize, GroupStackLimit>) -> bool {
    matches!(r, Err(GroupStackLimit::Malformed))
}
fn too_deep(r: Result<usize, GroupStackLimit>) -> bool {
    matches!(r, Err(GroupStackLimit::GroupDepthExceeded))
}

/// `d` start keys of field 5 then `ends` end keys of field 5, in `buf`; returns the length.
fn nest(buf: &mut [u8; 160], d: usize, ends: usize) -> usize {
    let mut n = 0;
    for slot in buf.iter_mut().take(d) {
        *slot = 43;
        n += 1;
    }
    for slot in buf.iter_mut().skip(d).take(ends) {
        *slot = 44;
        n += 1;
    }
    n
}

pub fn uvh_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    // varint: shortest encoding, zero padding and round trip (tests/wire.rs + sweeps)
    for (value, size) in [
        (0u64, 1usize),
        (127, 1),
        (128, 2),
        (16_383, 2),
        (16_384, 3),
        (u64::from(u32::MAX), 5),
        ((1 << 63) - 1, 9),
        (1 << 63, 10),
        (u64::MAX, 10),
    ] {
        let (encoded, count) = write_varint(black_box(value));
        check("write_varint size", count == size);
        check("write_varint zero tail", encoded.iter().skip(size).all(|b| *b == 0));
        check("read_varint round trip", read_varint(&encoded) == Some((value, size)));
    }
    check("write_varint 300", write_varint(300) == ([172, 2, 0, 0, 0, 0, 0, 0, 0, 0], 2));
    for shift in 0..64u32 {
        for delta in [0u64, 1, 2] {
            let value = (1u64 << shift).wrapping_sub(delta);
            let (encoded, count) = write_varint(black_box(value));
            let bits = 64 - value.leading_zeros() as usize;
            check("varint length", count == bits.max(1).div_ceil(7));
            check("varint sweep", read_varint(&encoded[..count]) == Some((value, count)));
        }
    }
    for value in 0..2048u64 {
        let (encoded, count) = write_varint(black_box(value));
        check("varint small", read_varint(&encoded) == Some((value, count)));
    }
    check("varint empty", read_varint(&[]).is_none());
    check("varint non-minimal", read_varint(&[128, 0, 7]) == Some((0, 2)));
    check("varint unterminated", read_varint(&[128; 10]).is_none());
    check("varint tenth overflow", read_varint(&[255, 255, 255, 255, 255, 255, 255, 255, 255, 2]).is_none());
    check("varint ten zero", read_varint(&[128, 128, 128, 128, 128, 128, 128, 128, 128, 0]) == Some((0, 10)));
    check("varint5 six", read_varint_at_most_five_bytes(&[128, 128, 128, 128, 128, 1]).is_none());
    check("varint5 wide", read_varint_at_most_five_bytes(&[255, 255, 255, 255, 127]) == Some(((1 << 35) - 1, 5)));
    check("uint32 max", matches!(read_uint32(&[255, 255, 255, 255, 15]), Ok((u32::MAX, 5))));
    check("uint32 range", matches!(read_uint32(&[128, 128, 128, 128, 16]), Err(VarintError::OutOfRange)));
    check("uint32 malformed", matches!(read_uint32(&[128, 128]), Err(VarintError::Malformed)));
    // tag: field validation and wire codes
    check("key 7", !is_valid_field_key(7));
    check("key 8", is_valid_field_key(8));
    check("key max", is_valid_field_key(0xffff_ffff));
    check("key over", !is_valid_field_key(0x1_0000_0000));
    for key in 0..=127u8 {
        let expect = (key >= 8).then_some((u32::from(key >> 3), key & 7, u64::from(key), 1usize));
        let got = read_tag(&[key, 0]).map(|(t, n)| (t.field_number(), t.wire_type(), t.raw_key(), n));
        check("read_tag one byte", got == expect);
    }
    check("read_tag wide", read_tag(&[128, 128, 128, 128, 16]).is_none());
    for raw in 0..=255u8 {
        check("wire type", WireType::from_raw(raw).map(WireType::as_raw) == (raw < 6).then_some(raw));
    }
    for field in [1u32, 63, (1 << 29) - 1] {
        for code in 0..=7u8 {
            let raw = 8 * u64::from(field) + u64::from(code);
            let (bytes, _) = write_varint(raw);
            for key in [WireTag::new(field, code), WireTag::from_raw_key(raw), read_tag(&bytes).map(|(k, _)| k)] {
                check("tag triple", key.map(|k| (k.field_number(), k.wire_type(), k.raw_key())) == Some((field, code, raw)));
            }
        }
    }
    for field in [0, 1 << 29, u32::MAX] {
        check("new field range", WireTag::new(field, 0).is_none());
    }
    for code in [8, 255] {
        check("new code range", WireTag::new(1, code).is_none());
    }
    for raw in [0, 7, 1 << 32, u64::MAX] {
        check("raw key range", WireTag::from_raw_key(raw).is_none());
    }
    // length-delimited bodies
    check("block empty", read_length_delimited(&[128, 0, 9]) == Some((2, 0)));
    check("block two", read_length_delimited(&[2, 44, 44]) == Some((1, 2)));
    check("block short", read_length_delimited(&[2, 44]).is_none());
    check("block int32", read_length_delimited(&[128, 128, 128, 128, 8]).is_none());
    // skip_field / skip_group (skip_value and skip_fixed are reached through both)
    check("skip varint", ok(skip_field(1, 0, &[128, 1, 7]), 2));
    check("skip fixed64", ok(skip_field(1, 1, &[0; 9]), 8));
    check("skip fixed64 short", malformed(skip_field(1, 1, &[0; 7])));
    check("skip block", ok(skip_field(1, 2, &[2, 44, 44, 7]), 3));
    check("skip fixed32", ok(skip_field(1, 5, &[0; 5]), 4));
    check("skip fixed32 short", malformed(skip_field(1, 5, &[0; 3])));
    for code in [4u8, 6, 7, 8, 255] {
        check("skip reserved", malformed(skip_field(1, code, &[0; 9])));
    }
    let body = [8, 128, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 44, 13, 0, 0, 0, 0, 11, 12, 19, 20, 44, 0];
    check("group mixed", ok(skip_group(5, &body), 25));
    for input in [&[11, 44, 12][..], &[12], &[9, 1], &[8, 128], &[10, 2, 1], &[13, 0], &[14], &[15], &[4], &[]] {
        check("group malformed", malformed(skip_group(5, input)));
    }
    let mut buf = [0u8; 160];
    for d in 0..=70usize {
        let n = nest(&mut buf, d, d + 1);
        let r = skip_field(5, 3, &buf[..n]);
        let expect = if d < MAX_GROUP_DEPTH { ok(r, n) } else { too_deep(r) };
        check("depth nested", expect);
        let n = nest(&mut buf, d, d);
        let r = skip_group(5, &buf[..n]);
        check("depth unclosed", if d < MAX_GROUP_DEPTH { malformed(r) } else { too_deep(r) });
    }
    let mut siblings = [0u8; 261];
    for (i, slot) in siblings.iter_mut().enumerate() {
        *slot = if i == 260 { 44 } else if i % 2 == 0 { 11 } else { 12 };
    }
    check("group siblings", ok(skip_group(5, &siblings), 261));
    // crate-level example: walk a two-field message
    let message = [0x08, 0x96, 0x01, 0x12, 0x02, b'h', b'i'];
    let (mut offset, mut fields) = (0usize, 0u32);
    while let Some(rest) = message.get(offset..).filter(|r| !r.is_empty()) {
        let Some((key, key_len)) = read_tag(rest) else { break };
        let Ok(len) = skip_field(key.field_number(), key.wire_type(), &rest[key_len..]) else { break };
        offset += key_len + len;
        fields += 1;
    }
    check("message walk", offset == message.len() && fields == 2);
}
