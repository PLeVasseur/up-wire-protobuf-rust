// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for `up-wire-protobuf-core` (`QEMU_EMULATED_ONLY`): wire
//! primitive sweeps, `UUID` / `UStatus` codec checks, canonical varint checks,
//! uProtocol UUIDv7 validation, and `up_core::WireCodec` framed round-trips
//! ported to a `no_std` check callback (`check(name, ok)`).

use core::hint::black_box;
use up_core::wire::{decode_framed, encode_framed};
use up_core::{
    AuthorityName, EncodingId, EntityId, NoEnvelope, UAttributes, UAttributesRef, UMessage,
    UMessageType, UPriority, UStatus, UStatusCode, UUri, WireCodec, UUID,
};
use up_wire_protobuf_core::skip::{skip_field, skip_group, GroupStackLimit, MAX_GROUP_DEPTH};
use up_wire_protobuf_core::tag::{is_valid_field_key, read_tag, WireTag, WireType};
use up_wire_protobuf_core::varint::{
    read_canonical_uint32, read_canonical_varint, read_length_delimited, read_uint32, read_varint,
    read_varint_at_most_five_bytes, write_varint, VarintError,
};
use up_wire_protobuf_core::{
    decode_status, decode_uattributes, decode_umessage, decode_uprotocol_uuid, decode_uuid,
    decode_uuri, encode_status, encode_uattributes, encode_umessage, encode_uuid, encode_uuri,
    DecodeError, EncodeError, OwnedMessage, OwnedStatus, ProtobufAttributesCodec,
    ProtobufMessageCodec, ProtobufStatusCodec, ProtobufUUriCodec, ProtobufUuidCodec, UriDescriptor,
    MAX_UUID_LEN, MAX_UURI_LEN, PROTOBUF_WIRE_FORMAT_ID,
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

pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    // varint: shortest encoding, zero padding, wire read, and canonical read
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
        check(
            "write_varint zero tail",
            encoded.iter().skip(size).all(|b| *b == 0),
        );
        check(
            "read_varint round trip",
            read_varint(&encoded) == Some((value, size)),
        );
        check(
            "read_canonical_varint round trip",
            read_canonical_varint(&encoded) == Some((value, size)),
        );
    }
    check(
        "write_varint 300",
        write_varint(300) == ([172, 2, 0, 0, 0, 0, 0, 0, 0, 0], 2),
    );
    for shift in 0..64u32 {
        for delta in [0u64, 1, 2] {
            let value = (1u64 << shift).wrapping_sub(delta);
            let (encoded, count) = write_varint(black_box(value));
            let bits = 64 - value.leading_zeros() as usize;
            check("varint length", count == bits.max(1).div_ceil(7));
            check(
                "varint sweep",
                read_varint(&encoded[..count]) == Some((value, count)),
            );
            check(
                "canonical varint sweep",
                read_canonical_varint(&encoded[..count]) == Some((value, count)),
            );
        }
    }
    for value in 0..2048u64 {
        let (encoded, count) = write_varint(black_box(value));
        check(
            "varint small",
            read_varint(&encoded) == Some((value, count)),
        );
        check(
            "canonical varint small",
            read_canonical_varint(&encoded) == Some((value, count)),
        );
    }
    check("varint empty", read_varint(&[]).is_none());
    check(
        "varint non-minimal wire",
        read_varint(&[128, 0, 7]) == Some((0, 2)),
    );
    check(
        "canonical varint rejects overlong zero",
        read_canonical_varint(&[128, 0, 7]).is_none(),
    );
    check(
        "canonical varint rejects overlong one",
        read_canonical_varint(&[129, 0]).is_none(),
    );
    check(
        "canonical varint rejects ten zero",
        read_canonical_varint(&[128, 128, 128, 128, 128, 128, 128, 128, 128, 0]).is_none(),
    );
    check("varint unterminated", read_varint(&[128; 10]).is_none());
    check(
        "varint tenth overflow",
        read_varint(&[255, 255, 255, 255, 255, 255, 255, 255, 255, 2]).is_none(),
    );
    check(
        "varint ten zero",
        read_varint(&[128, 128, 128, 128, 128, 128, 128, 128, 128, 0]) == Some((0, 10)),
    );
    check(
        "varint5 six",
        read_varint_at_most_five_bytes(&[128, 128, 128, 128, 128, 1]).is_none(),
    );
    check(
        "varint5 wide",
        read_varint_at_most_five_bytes(&[255, 255, 255, 255, 127]) == Some(((1 << 35) - 1, 5)),
    );
    check(
        "uint32 max",
        matches!(read_uint32(&[255, 255, 255, 255, 15]), Ok((u32::MAX, 5))),
    );
    check(
        "uint32 range",
        matches!(
            read_uint32(&[128, 128, 128, 128, 16]),
            Err(VarintError::OutOfRange)
        ),
    );
    check(
        "uint32 malformed",
        matches!(read_uint32(&[128, 128]), Err(VarintError::Malformed)),
    );
    check(
        "canonical uint32 max",
        matches!(
            read_canonical_uint32(&[255, 255, 255, 255, 15]),
            Ok((u32::MAX, 5))
        ),
    );
    check(
        "canonical uint32 overlong",
        matches!(
            read_canonical_uint32(&[128, 0]),
            Err(VarintError::Malformed)
        ),
    );
    check(
        "canonical uint32 range",
        matches!(
            read_canonical_uint32(&[128, 128, 128, 128, 16]),
            Err(VarintError::OutOfRange)
        ),
    );

    // tag: field validation and wire codes
    check("key 7", !is_valid_field_key(7));
    check("key 8", is_valid_field_key(8));
    check("key max", is_valid_field_key(0xffff_ffff));
    check("key over", !is_valid_field_key(0x1_0000_0000));
    for key in 0..=127u8 {
        let expect = (key >= 8).then_some((u32::from(key >> 3), key & 7, u64::from(key), 1usize));
        let got =
            read_tag(&[key, 0]).map(|(t, n)| (t.field_number(), t.wire_type(), t.raw_key(), n));
        check("read_tag one byte", got == expect);
    }
    check(
        "read_tag wide",
        read_tag(&[128, 128, 128, 128, 16]).is_none(),
    );
    for raw in 0..=255u8 {
        check(
            "wire type",
            WireType::from_raw(raw).map(WireType::as_raw) == (raw < 6).then_some(raw),
        );
    }
    for field in [1u32, 63, (1 << 29) - 1] {
        for code in 0..=7u8 {
            let raw = 8 * u64::from(field) + u64::from(code);
            let (bytes, _) = write_varint(raw);
            for key in [
                WireTag::new(field, code),
                WireTag::from_raw_key(raw),
                read_tag(&bytes).map(|(k, _)| k),
            ] {
                check(
                    "tag triple",
                    key.map(|k| (k.field_number(), k.wire_type(), k.raw_key()))
                        == Some((field, code, raw)),
                );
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
    check(
        "block empty",
        read_length_delimited(&[128, 0, 9]) == Some((2, 0)),
    );
    check(
        "block two",
        read_length_delimited(&[2, 44, 44]) == Some((1, 2)),
    );
    check("block short", read_length_delimited(&[2, 44]).is_none());
    check(
        "block int32",
        read_length_delimited(&[128, 128, 128, 128, 8]).is_none(),
    );

    // skip_field / skip_group
    check("skip varint", ok(skip_field(1, 0, &[128, 1, 7]), 2));
    check("skip fixed64", ok(skip_field(1, 1, &[0; 9]), 8));
    check("skip fixed64 short", malformed(skip_field(1, 1, &[0; 7])));
    check("skip block", ok(skip_field(1, 2, &[2, 44, 44, 7]), 3));
    check("skip fixed32", ok(skip_field(1, 5, &[0; 5]), 4));
    check("skip fixed32 short", malformed(skip_field(1, 5, &[0; 3])));
    for code in [4u8, 6, 7, 8, 255] {
        check("skip reserved", malformed(skip_field(1, code, &[0; 9])));
    }
    let body = [
        8, 128, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 44, 13, 0, 0, 0, 0, 11, 12, 19, 20, 44, 0,
    ];
    check("group mixed", ok(skip_group(5, &body), 25));
    for input in [
        &[11, 44, 12][..],
        &[12],
        &[9, 1],
        &[8, 128],
        &[10, 2, 1],
        &[13, 0],
        &[14],
        &[15],
        &[4],
        &[],
    ] {
        check("group malformed", malformed(skip_group(5, input)));
    }
    let mut buf = [0u8; 160];
    for d in 0..=70usize {
        let n = nest(&mut buf, d, d + 1);
        let r = skip_field(5, 3, &buf[..n]);
        let expect = if d < MAX_GROUP_DEPTH {
            ok(r, n)
        } else {
            too_deep(r)
        };
        check("depth nested", expect);
        let n = nest(&mut buf, d, d);
        let r = skip_group(5, &buf[..n]);
        check(
            "depth unclosed",
            if d < MAX_GROUP_DEPTH {
                malformed(r)
            } else {
                too_deep(r)
            },
        );
    }
    let mut siblings = [0u8; 261];
    for (i, slot) in siblings.iter_mut().enumerate() {
        *slot = if i == 260 {
            44
        } else if i % 2 == 0 {
            11
        } else {
            12
        };
    }
    check("group siblings", ok(skip_group(5, &siblings), 261));

    // crate-level example: walk a two-field message
    let message = [0x08, 0x96, 0x01, 0x12, 0x02, b'h', b'i'];
    let (mut offset, mut fields) = (0usize, 0u32);
    while let Some(rest) = message.get(offset..).filter(|r| !r.is_empty()) {
        let Some((key, key_len)) = read_tag(rest) else {
            break;
        };
        let Ok(len) = skip_field(key.field_number(), key.wire_type(), &rest[key_len..]) else {
            break;
        };
        offset += key_len + len;
        fields += 1;
    }
    check("message walk", offset == message.len() && fields == 2);

    smoke_uuid(check);
    smoke_uuri(check);
    smoke_status(check);
    smoke_uattributes_and_umessage(check);
    smoke_wire_codecs(check);
}

fn malformed_err<T>(r: Result<T, DecodeError>) -> bool {
    matches!(r, Err(DecodeError::Malformed))
}

/// An 18-byte `UUID` message with both words (fields 1 and 2, `fixed64`).
fn uuid_wire(msb: u64, lsb: u64) -> [u8; 18] {
    let (m, l) = (msb.to_le_bytes(), lsb.to_le_bytes());
    let mut w = [0u8; 18];
    w[0] = 0x09;
    w[9] = 0x11;
    for i in 0..8 {
        w[1 + i] = m[i];
        w[10 + i] = l[i];
    }
    w
}

fn smoke_uuid(check: &mut dyn FnMut(&'static str, bool)) {
    let rows: [(u64, u64, [u8; 18]); 2] = [
        (
            0x0000_0000_0001_7000,
            0x8010_1010_1010_1a1a,
            [
                0x09, 0x00, 0x70, 0x01, 0, 0, 0, 0, 0, 0x11, 0x1a, 0x1a, 0x10, 0x10, 0x10, 0x10,
                0x10, 0x80,
            ],
        ),
        (
            0xFFFF_FFFF_FFFF_7000,
            0x8010_FFAA_BB99_7700,
            [
                0x09, 0x00, 0x70, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x11, 0x00, 0x77, 0x99, 0xbb,
                0xaa, 0xff, 0x10, 0x80,
            ],
        ),
    ];
    for (msb, lsb, wire) in rows {
        let id = decode_uuid(black_box(&wire));
        check(
            "uuid gherkin decode",
            matches!(id, Ok(u) if u.msb() == msb && u.lsb() == lsb),
        );
        check(
            "uuid gherkin uprotocol decode",
            decode_uprotocol_uuid(black_box(&wire)) == Ok(UUID::from_words(msb, lsb)),
        );
        if let Ok(u) = id {
            let mut buf = [0u8; 18];
            check(
                "uuid gherkin encode",
                encode_uuid(&u, &mut buf) == Ok(18) && buf == wire,
            );
        }
    }
    check(
        "uprotocol uuid rejects empty/nil",
        decode_uprotocol_uuid(&[]) == Err(DecodeError::InvalidUuid),
    );
    let v4_wire = uuid_wire(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f);
    check(
        "uprotocol uuid rejects v4",
        decode_uprotocol_uuid(&v4_wire) == Err(DecodeError::InvalidUuid),
    );
    let bad_var_wire = uuid_wire(0x0190_e4c3_1a2b_7c3d, 0xce4f_5a6b_7c8d_9e0f);
    check(
        "uprotocol uuid rejects bad variant",
        decode_uprotocol_uuid(&bad_var_wire) == Err(DecodeError::InvalidUuid),
    );
    for shift in 0..64u32 {
        for (msb, lsb, len) in [
            (1u64 << shift, 0u64, 9usize),
            (0, 1u64 << shift, 9),
            (1u64 << shift, u64::MAX, 18),
        ] {
            let Ok(u) = decode_uuid(&uuid_wire(msb, lsb)) else {
                check("uuid sweep decode", false);
                continue;
            };
            check("uuid sweep words", u == UUID::from_words(msb, lsb));
            let mut buf = [0xA5u8; 20];
            check("uuid sweep length", encode_uuid(&u, &mut buf) == Ok(len));
            check(
                "uuid sweep tail kept",
                buf[len..].iter().all(|b| *b == 0xA5),
            );
            check("uuid sweep round trip", decode_uuid(&buf[..len]) == Ok(u));
            let mut short = [0xA5u8; 18];
            let refused =
                encode_uuid(&u, &mut short[..len - 1]) == Err(EncodeError::OutputTooSmall);
            check("uuid too short, untouched", refused && short == [0xA5; 18]);
        }
    }
    let empty = decode_uuid(&[]);
    check(
        "uuid empty",
        matches!(empty, Ok(u) if u.msb() == 0 && u.lsb() == 0),
    );
    if let Ok(u) = empty {
        check("uuid zero encodes empty", encode_uuid(&u, &mut []) == Ok(0));
    }
    let wire: [u8; 43] = [
        0x18, 0x96, 0x01, 0x22, 0x02, 0xaa, 0xbb, 0x2d, 1, 2, 3, 4, 0x33, 0x3b, 0x3c, 0x34, 0x09,
        1, 0, 0, 0, 0, 0, 0, 0, 0x11, 2, 0, 0, 0, 0, 0, 0, 0, 0x09, 9, 0, 0, 0, 0, 0, 0, 0,
    ];
    check(
        "uuid unknown fields",
        matches!(decode_uuid(&wire[..34]), Ok(u) if u.msb() == 1 && u.lsb() == 2),
    );
    check(
        "uuid last wins",
        matches!(decode_uuid(&wire), Ok(u) if u.msb() == 9),
    );
    let mut buf = [0u8; 160];
    for d in 0..=70usize {
        let n = nest(&mut buf, d, d);
        let r = decode_uuid(&buf[..n]);
        check(
            "uuid depth",
            if d <= MAX_GROUP_DEPTH {
                r.is_ok()
            } else {
                matches!(r, Err(DecodeError::GroupDepthExceeded))
            },
        );
    }
    let bad: [&[u8]; 10] = [
        &[0x08, 0x01],
        &[0x09, 1, 2, 3],
        &[0x00],
        &[0x2c],
        &[0x2b, 0x34],
        &[0x2b],
        &[0x1e],
        &[0x22, 0x05, 1],
        &[
            0x18, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02,
        ],
        &[0x12, 0x00],
    ];
    for wire in bad {
        check(
            "uuid malformed",
            malformed_err(decode_uuid(black_box(wire))),
        );
    }
}

/// `[0x08] ++ varint(code as i64 as u64)` (empty for zero), then `[0x12, 1, b'm']`.
fn status_wire(code: i32, out: &mut [u8; 16]) -> usize {
    let mut n = 0;
    if code != 0 {
        out[0] = 0x08;
        let (v, len) = write_varint(code as i64 as u64);
        out[1..1 + len].copy_from_slice(&v[..len]);
        n = 1 + len;
    }
    out[n..n + 3].copy_from_slice(&[0x12, 1, b'm']);
    n + 3
}

fn smoke_status(check: &mut dyn FnMut(&'static str, bool)) {
    for code in [
        0i32,
        1,
        5,
        13,
        16,
        17,
        127,
        128,
        1000,
        -1,
        -16,
        i32::MIN,
        i32::MAX,
    ] {
        let mut wire = [0u8; 16];
        let n = status_wire(black_box(code), &mut wire);
        let Ok(view) = decode_status(&wire[..n]) else {
            check("status decode", false);
            continue;
        };
        check("status code", view.code().raw_code() == code);
        check("status message", view.message() == Some("m"));
        check(
            "status no details",
            view.detail_count() == 0 && view.details().next().is_none(),
        );
        let status = UStatus::from_raw(code, Some("m"));
        check("status value", view.to_status(&mut []) == Some(status));
        let mut out = [0xA5u8; 16];
        let short = encode_status(&status, &mut out[..n - 1]);
        check(
            "status too short, untouched",
            short == Err(EncodeError::OutputTooSmall) && out == [0xA5; 16],
        );
        let enc = encode_status(&status, &mut out);
        check(
            "status encode round trip",
            enc == Ok(n) && out[..n] == wire[..n],
        );
        check("status tail kept", out[n..].iter().all(|b| *b == 0xA5));
    }
    let wire = [
        0x08, 0x0a, 0x1a, 0x03, 0x0a, 0x01, b'x', 0x1a, 0x02, 0x12, 0x00,
    ];
    let details = [&wire[4..7], &wire[9..11]];
    if let Ok(view) = decode_status(black_box(&wire)) {
        check(
            "status details",
            view.detail_count() == 2 && view.message().is_none(),
        );
        check("status detail order", view.details().eq(details));
        let mut slots: [&[u8]; 3] = [&[]; 3];
        let status = UStatus::with_details(UStatusCode::from_raw(10), None, &details);
        check(
            "status to_status",
            view.to_status(&mut slots) == Some(status),
        );
        check(
            "status to_status too few",
            view.to_status(&mut slots[..1]).is_none(),
        );
        let mut out = [0u8; 11];
        check(
            "status encode details",
            encode_status(&status, &mut out) == Ok(11) && out == wire,
        );
    } else {
        check("status details decode", false);
    }
    for (index, bad) in [
        (0usize, [&[0x0a, 0x01, 0xff][..], details[0]]),
        (1, [details[0], &[0x0a, 0x01, 0xff]]),
    ] {
        let mut out = [0xA5u8; 32];
        let r = encode_status(
            &UStatus::with_details(UStatusCode::from_raw(1), Some("m"), &bad),
            &mut out,
        );
        let expect = EncodeError::InvalidDetail {
            index,
            reason: DecodeError::Malformed,
        };
        check(
            "status invalid any refused, untouched",
            r == Err(expect) && out == [0xA5; 32],
        );
    }
    let malformed: [&[u8]; 8] = [
        &[0x08],
        &[0x0a, 0x00],
        &[0x12, 0x01, 0xff],
        &[0x12, 0x02, 0xc0, 0x80],
        &[0x12, 0x03, 0xed, 0xa0, 0x80],
        &[0x1a, 0x02, 0x0a, 0x05],
        &[0x1a, 0x01, 0x10],
        &[0x1a, 0x00, 0x0c],
    ];
    for wire in malformed {
        check(
            "status malformed",
            malformed_err(decode_status(black_box(wire))),
        );
    }
    check(
        "status out of range",
        matches!(
            decode_status(&[0x08, 0x80, 0x80, 0x80, 0x80, 0x10]),
            Err(DecodeError::OutOfRange)
        ),
    );
    let mut deep = [0u8; 160];
    for (d, depth_err) in [(64usize, false), (65, true)] {
        deep[0] = 0x1a;
        deep[1] = (2 * d) as u8 | 0x80;
        deep[2] = 1;
        let n = 3 + nest_into(&mut deep[3..], d);
        let r = decode_status(&deep[..n]);
        check(
            "status detail depth",
            if depth_err {
                matches!(r, Err(DecodeError::GroupDepthExceeded))
            } else {
                r.is_ok()
            },
        );
    }
    let utf8: [(&[u8], bool); 10] = [
        (b"a", true),
        (&[0xc3, 0xa9], true),
        (&[0xe2, 0x82, 0xac], true),
        (&[0xf0, 0x9f, 0x98, 0x80], true),
        (&[0xf4, 0x8f, 0xbf, 0xbf], true),
        (&[0xc1, 0xbf], false),
        (&[0xe0, 0x9f, 0xbf], false),
        (&[0xf4, 0x90, 0x80, 0x80], false),
        (&[0xf8, 0x88, 0x80, 0x80], false),
        (&[0xe2, 0x82], false),
    ];
    for (text, valid) in utf8 {
        let mut wire = [0u8; 8];
        wire[0] = 0x12;
        wire[1] = text.len() as u8;
        wire[2..2 + text.len()].copy_from_slice(text);
        let r = decode_status(&wire[..2 + text.len()]);
        check("status utf8", r.is_ok() == valid);
        if let Ok(view) = r {
            check(
                "status utf8 text",
                view.message().map(str::as_bytes) == Some(text),
            );
        }
    }
}

#[inline(never)]
fn smoke_uuri(check: &mut dyn FnMut(&'static str, bool)) {
    check(
        "uuri current limits",
        UriDescriptor::Current.numeric_limit(2) == 65_536
            && UriDescriptor::Current.numeric_limit(3) == 65_536
            && UriDescriptor::Current.numeric_limit(4) == 256
            && UriDescriptor::Current.numeric_limit(5) == 65_536,
    );
    check(
        "uuri packed limits",
        UriDescriptor::PackedAdapter.numeric_limit(2) == (1u64 << 32)
            && UriDescriptor::PackedAdapter.numeric_limit(3) == 256
            && UriDescriptor::PackedAdapter.numeric_limit(4) == 65_536
            && !UriDescriptor::PackedAdapter.is_known_numeric_field(5),
    );
    let empty_zero =
        UUri::from_packed_fields(AuthorityName::empty(), EntityId::from_packed(0), 0, 0);
    check(
        "uuri empty encode",
        encode_uuri(&empty_zero, &mut []) == Ok(0),
    );
    check(
        "uuri empty decode",
        decode_uuri(UriDescriptor::Current, &[]) == Ok(empty_zero),
    );
    if let Ok(auth) = AuthorityName::from_utf8_bytes(b"vcu-1") {
        let uri = UUri::from_packed_fields(auth, EntityId::from_parts(0x10A, 2), 1, 0x8001);
        let mut buf = [0xA5u8; MAX_UURI_LEN];
        let enc = encode_uuri(black_box(&uri), &mut buf);
        check("uuri canonical encode", enc == Ok(18));
        if let Ok(len) = enc {
            check(
                "uuri canonical decode",
                decode_uuri(UriDescriptor::Current, &buf[..len]).as_ref() == Ok(&uri),
            );
            check("uuri tail kept", buf[len..].iter().all(|b| *b == 0xA5));
        }
        let mut short = [0xA5u8; 4];
        check(
            "uuri short buffer atomic",
            encode_uuri(&uri, &mut short) == Err(EncodeError::OutputTooSmall)
                && short == [0xA5u8; 4],
        );
    } else {
        check("uuri auth construct", false);
    }
    let stage5 = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
    if let Ok(decoded) = decode_uuri(UriDescriptor::PackedAdapter, black_box(&stage5)) {
        check(
            "uuri stage5 packed fields",
            decoded.authority_bytes().is_empty()
                && decoded.uentity_type_id() == 1
                && decoded.uentity_instance_id() == 1
                && decoded.uentity_major_version() == 1
                && decoded.resource_id() == 0,
        );
    } else {
        check("uuri stage5 packed decode", false);
    }
    check(
        "uuri stage5 missing auth refused",
        decode_uuri(UriDescriptor::PackedAdapter, &stage5[2..]) == Err(DecodeError::Malformed),
    );
    check(
        "uuri current overwidth refused",
        decode_uuri(
            UriDescriptor::Current,
            &[0x10, 0x80, 0x80, 0x04, 0x10, 0x01],
        ) == Err(DecodeError::OutOfRange),
    );
    check(
        "uuri packed overwidth field2 refused",
        decode_uuri(
            UriDescriptor::PackedAdapter,
            &[
                0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x10, 0x18, 0x01, 0x20, 0x01,
            ],
        ) == Err(DecodeError::OutOfRange),
    );
    check(
        "uuri overlong utf8 refused",
        decode_uuri(UriDescriptor::Current, &[0x0A, 0x02, 0xC0, 0x80])
            == Err(DecodeError::Malformed),
    );
}

fn smoke_wire_codecs(check: &mut dyn FnMut(&'static str, bool)) {
    check(
        "uuid codec format id",
        ProtobufUuidCodec.wire_format() == PROTOBUF_WIRE_FORMAT_ID,
    );
    let v7 = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let mut wire = [0xA5u8; 32];
    let enc = encode_framed(&ProtobufUuidCodec, &NoEnvelope, &v7, &mut wire);
    check("framed uuid encode", enc == Ok(MAX_UUID_LEN));
    if let Ok(len) = enc {
        let mut out = UUID::NIL;
        check(
            "framed uuid decode",
            decode_framed(&ProtobufUuidCodec, &NoEnvelope, &wire[..len], &mut out) == Ok(())
                && out == v7,
        );
    }
    check(
        "framed uuid rejects nil encode",
        encode_framed(&ProtobufUuidCodec, &NoEnvelope, &UUID::NIL, &mut wire)
            == Err(UStatusCode::INVALID_ARGUMENT),
    );
    let mut keep = v7;
    check(
        "framed uuid rejects nil decode atomically",
        decode_framed(&ProtobufUuidCodec, &NoEnvelope, &[], &mut keep)
            == Err(UStatusCode::INVALID_ARGUMENT)
            && keep == v7,
    );

    let sc = ProtobufStatusCodec::<32>;
    check(
        "status codec format id",
        sc.wire_format() == PROTOBUF_WIRE_FORMAT_ID,
    );
    if let Ok(owned) = OwnedStatus::<32>::with_message(UStatusCode::NOT_FOUND, Some("gone")) {
        let mut sbuf = [0xA5u8; 64];
        let senc = encode_framed(&sc, &NoEnvelope, &owned, &mut sbuf);
        check("framed status encode", senc.is_ok());
        if let Ok(len) = senc {
            let mut decoded = OwnedStatus::<32>::EMPTY;
            check(
                "framed status decode",
                decode_framed(&sc, &NoEnvelope, &sbuf[..len], &mut decoded) == Ok(())
                    && decoded == owned,
            );
        }
        let mut keep_status = owned;
        check(
            "framed status rejects details atomically",
            decode_framed(
                &sc,
                &NoEnvelope,
                b"\x08\x05\x1a\x03\x0a\x01x",
                &mut keep_status,
            ) == Err(UStatusCode::RESOURCE_EXHAUSTED)
                && keep_status == owned,
        );
    } else {
        check("owned status construct", false);
    }

    smoke_uuri_codec(check);
    smoke_attributes_codec(check);
    smoke_message_codec(check);
}

#[inline(never)]
fn smoke_uattributes_and_umessage(check: &mut dyn FnMut(&'static str, bool)) {
    let empty = UAttributesRef::empty();
    check(
        "uattributes empty encode",
        encode_uattributes(&empty, &mut []) == Ok(0),
    );
    check(
        "umessage empty encode",
        encode_umessage(&UMessage::empty(), &mut []) == Ok(0),
    );
    let mut empty_pay = [0u8; 4];
    check(
        "umessage present empty payload",
        encode_umessage(&UMessage::new(empty.clone(), Some(&[])), &mut empty_pay) == Ok(2)
            && empty_pay[..2] == [0x12, 0x00],
    );

    let id = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let req_id = UUID::from_words(0x0190_e4c3_1a2b_7000, 0x8000_0000_0000_0001);
    let src = UUri::from_packed_fields(
        AuthorityName::empty(),
        EntityId::from_parts(0x10AB, 1),
        1,
        0x8001,
    );
    let dst = UUri::from_packed_fields(
        AuthorityName::empty(),
        EntityId::from_parts(0x20CD, 2),
        1,
        0,
    );
    let mut hdr = UAttributesRef::empty();
    hdr.id = Some(id);
    hdr.kind = Some(UMessageType::Request);
    hdr.source = Some(&src);
    hdr.sink = Some(&dst);
    hdr.priority = UPriority::CS5.to_i32();
    hdr.ttl = 5000;
    hdr.permission_level = Some(0);
    hdr.commstatus = Some(UStatusCode::from_raw(-1));
    hdr.request_id = Some(req_id);
    hdr.token = Some(b"tok");
    hdr.traceparent = Some(b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01");
    hdr.encoding = Some(EncodingId(2));

    let mut abuf = [0xA5u8; 256];
    let aenc = encode_uattributes(black_box(&hdr), &mut abuf);
    check("uattributes full encode", aenc.is_ok());
    if let Ok(alen) = aenc {
        check(
            "uattributes tail kept",
            abuf[alen..].iter().all(|&b| b == 0xA5),
        );
        if let Ok(dec) = decode_uattributes(UriDescriptor::Current, &abuf[..alen]) {
            check(
                "uattributes full round trip",
                dec.as_attributes_ref() == Ok(hdr.clone()),
            );
        } else {
            check("uattributes full decode", false);
        }
    }

    let msg = UMessage::new(hdr, Some(b"payload"));
    let mut mbuf = [0x5Au8; 256];
    let menc = encode_umessage(black_box(&msg), &mut mbuf);
    check("umessage full encode", menc.is_ok());
    if let Ok(mlen) = menc {
        check(
            "umessage tail kept",
            mbuf[mlen..].iter().all(|&b| b == 0x5A),
        );
        if let Ok(dec) = decode_umessage(UriDescriptor::Current, &mbuf[..mlen]) {
            check("umessage full round trip", dec.as_umessage() == Ok(msg));
        } else {
            check("umessage full decode", false);
        }
    }

    // Per-occurrence encoding width check (`65536` then `2` must fail).
    check(
        "uattributes encoding width rejected",
        decode_uattributes(
            UriDescriptor::Current,
            black_box(&[0x60, 0x80, 0x80, 0x04, 0x60, 0x02]),
        ) == Err(DecodeError::OutOfRange),
    );
    // PackedAdapter nested source merge across UMessage field-1 fragments.
    let packed_msg = [
        0x0A, 0x0A, 0x10, 0x01, 0x1A, 0x06, 0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x0A, 0x06, 0x1A,
        0x04, 0x18, 0x01, 0x20, 0x00, 0x12, 0x02, 0xCA, 0xFE,
    ];
    if let Ok(dec) = decode_umessage(UriDescriptor::PackedAdapter, black_box(&packed_msg)) {
        check(
            "umessage packed merge",
            dec.attributes().kind() == Ok(Some(UMessageType::Publish))
                && dec.attributes().source().map(UUri::uentity_type_id) == Some(1)
                && dec.attributes().source().map(UUri::uentity_instance_id) == Some(1)
                && dec.payload() == Some(&[0xCA, 0xFE][..]),
        );
    } else {
        check("umessage packed merge decode", false);
    }

    // Invalid UTF-8 rejected on both decode and encode (leaving output untouched).
    check(
        "uattributes bad utf8 decode",
        decode_uattributes(UriDescriptor::Current, &[0x52, 0x01, 0xFF])
            == Err(DecodeError::Malformed),
    );
    let mut bad = UAttributesRef::empty();
    bad.token = Some(&[0xFF]);
    let mut untouched = [0xA5u8; 8];
    check(
        "uattributes bad utf8 encode atomic",
        encode_uattributes(&bad, &mut untouched) == Err(EncodeError::InvalidUtf8)
            && untouched == [0xA5u8; 8],
    );
}

#[inline(never)]
fn smoke_attributes_codec(check: &mut dyn FnMut(&'static str, bool)) {
    let cur = ProtobufAttributesCodec::<16, 64>::CURRENT;
    let packed = ProtobufAttributesCodec::<16, 64>::PACKED_ADAPTER;
    check(
        "attributes codec format id",
        cur.wire_format() == PROTOBUF_WIRE_FORMAT_ID
            && packed.wire_format() == PROTOBUF_WIRE_FORMAT_ID,
    );
    let view = UAttributesRef::empty()
        .with_ttl(1234)
        .with_token(b"abc")
        .with_encoding(EncodingId(2));
    let mut owned = UAttributes::<16, 64>::EMPTY;
    check("owned attrs copy", owned.copy_from_raw_ref(&view).is_ok());
    let mut buf = [0xA5u8; 96];
    let enc = encode_framed(&cur, &NoEnvelope, &owned, &mut buf);
    check("framed attrs encode", enc.is_ok());
    if let Ok(len) = enc {
        let mut decoded = UAttributes::<16, 64>::EMPTY;
        check(
            "framed attrs decode",
            decode_framed(&cur, &NoEnvelope, &buf[..len], &mut decoded) == Ok(())
                && decoded == owned,
        );
    }
    check(
        "framed packed attrs refuses encode",
        encode_framed(&packed, &NoEnvelope, &owned, &mut buf) == Err(UStatusCode::UNIMPLEMENTED),
    );
    let mut keep = UAttributes::<4, 4>::EMPTY;
    let _ = keep.copy_from_raw_ref(&UAttributesRef::empty().with_ttl(7));
    check(
        "framed attrs rejects unknown kind atomically",
        decode_framed(
            &ProtobufAttributesCodec::<4, 4>::CURRENT,
            &NoEnvelope,
            &[0x10, 99],
            &mut keep,
        ) == Err(UStatusCode::INVALID_ARGUMENT)
            && keep.ttl() == 7,
    );
}

#[inline(never)]
fn smoke_message_codec(check: &mut dyn FnMut(&'static str, bool)) {
    let cur = ProtobufMessageCodec::<16, 64, 32>::CURRENT;
    let packed = ProtobufMessageCodec::<16, 64, 32>::PACKED_ADAPTER;
    check(
        "message codec format id",
        cur.wire_format() == PROTOBUF_WIRE_FORMAT_ID
            && packed.wire_format() == PROTOBUF_WIRE_FORMAT_ID,
    );
    let view = UAttributesRef::empty()
        .with_ttl(42)
        .with_encoding(EncodingId(2));
    let borrowed = UMessage::new(view, Some(b"hello"));
    let mut owned = OwnedMessage::<16, 64, 32>::EMPTY;
    check(
        "owned msg copy",
        owned.copy_from_umessage(&borrowed) == Ok(()),
    );
    let mut buf = [0xA5u8; 128];
    let enc = encode_framed(&cur, &NoEnvelope, &owned, &mut buf);
    check("framed msg encode", enc.is_ok());
    if let Ok(len) = enc {
        let mut decoded = OwnedMessage::<16, 64, 32>::EMPTY;
        check(
            "framed msg decode",
            decode_framed(&cur, &NoEnvelope, &buf[..len], &mut decoded) == Ok(())
                && decoded == owned,
        );
    }
    check(
        "framed packed msg refuses encode",
        encode_framed(&packed, &NoEnvelope, &owned, &mut buf) == Err(UStatusCode::UNIMPLEMENTED),
    );
    let mut keep = OwnedMessage::<4, 4, 2>::EMPTY;
    let _ = keep.copy_from_umessage(&UMessage::new(
        UAttributesRef::empty().with_ttl(9),
        Some(b"ok"),
    ));
    check(
        "framed msg rejects payload overflow atomically",
        decode_framed(
            &ProtobufMessageCodec::<4, 4, 2>::CURRENT,
            &NoEnvelope,
            b"\x0A\x02\x30\x01\x12\x03abc",
            &mut keep,
        ) == Err(UStatusCode::RESOURCE_EXHAUSTED)
            && keep.attributes().ttl() == 9
            && keep.payload() == Some(&b"ok"[..]),
    );
}

#[inline(never)]
fn smoke_uuri_codec(check: &mut dyn FnMut(&'static str, bool)) {
    let cur = ProtobufUUriCodec::CURRENT;
    let packed = ProtobufUUriCodec::PACKED_ADAPTER;
    check(
        "uuri codec format id",
        cur.wire_format() == PROTOBUF_WIRE_FORMAT_ID
            && packed.wire_format() == PROTOBUF_WIRE_FORMAT_ID,
    );
    if let Ok(uri) = UUri::local(0x10A, 2, 1, 0x8001) {
        let mut buf = [0xA5u8; MAX_UURI_LEN];
        let enc = encode_framed(&cur, &NoEnvelope, &uri, &mut buf);
        check("framed uuri encode", enc.is_ok());
        if let Ok(len) = enc {
            let mut decoded = UUri::any();
            check(
                "framed uuri decode",
                decode_framed(&cur, &NoEnvelope, &buf[..len], &mut decoded) == Ok(())
                    && decoded == uri,
            );
        }
        check(
            "framed packed uuri refuses encode",
            encode_framed(&packed, &NoEnvelope, &uri, &mut buf) == Err(UStatusCode::UNIMPLEMENTED),
        );
        let stage5 = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
        let mut out = UUri::any();
        check(
            "framed packed uuri decode",
            decode_framed(&packed, &NoEnvelope, &stage5, &mut out) == Ok(())
                && out.uentity_type_id() == 1
                && out.uentity_instance_id() == 1,
        );
    } else {
        check("uuri local construct", false);
    }
}

/// `d` start keys then `d` end keys of field 5 into `buf`; returns `2 * d`.
fn nest_into(buf: &mut [u8], d: usize) -> usize {
    for (i, slot) in buf.iter_mut().take(2 * d).enumerate() {
        *slot = if i < d { 43 } else { 44 };
    }
    2 * d
}
