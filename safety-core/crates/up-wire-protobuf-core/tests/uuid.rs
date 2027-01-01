// SPDX-License-Identifier: Apache-2.0
//! `UUID` protobuf codec tests, ported from the C5 handoff
//! (`HANDOFF_UUID_PROTOBUF_FOR_WIRE_CRATE.md`).
#![allow(
    clippy::arithmetic_side_effects,
    clippy::expect_used,
    clippy::indexing_slicing
)]

use up_core::UUID;
use up_wire_protobuf_core::{
    decode_uprotocol_uuid, decode_uuid, encode_uuid, DecodeError, MAX_UUID_LEN,
};

fn hex_bytes(text: &str) -> ([u8; 32], usize) {
    let mut out = [0u8; 32];
    let digits = text.as_bytes();
    for (i, pair) in digits.chunks(2).enumerate() {
        let s = core::str::from_utf8(pair).expect("ascii");
        out[i] = u8::from_str_radix(s, 16).expect("hex");
    }
    (out, digits.len() / 2)
}

/// `depth` unknown field-5 start-groups, then their end-groups.
fn nested_groups(depth: usize) -> ([u8; 256], usize) {
    let mut wire = [0x2c_u8; 256];
    for slot in wire.iter_mut().take(depth) {
        *slot = 0x2b;
    }
    (wire, 2 * depth)
}

/// `uuid_protobuf_serialization.feature`.
#[test]
fn gherkin_protobuf() {
    let rows = [
        (
            0x0000_0000_0001_7000_u64,
            0x8010_1010_1010_1a1a_u64,
            "090070010000000000111a1a101010101080",
        ),
        (
            0xFFFF_FFFF_FFFF_7000_u64,
            0x8010_FFAA_BB99_7700_u64,
            "090070ffffffffffff11007799bbaaff1080",
        ),
    ];
    for (msb, lsb, wire) in rows {
        let id = UUID::from_words(msb, lsb);
        let mut buf = [0; MAX_UUID_LEN];
        let len = encode_uuid(&id, &mut buf).expect("fits");
        assert_eq!(len, 18);
        assert_eq!(decode_uuid(&buf[..len]), Ok(id));
        let (given_bytes, given_len) = hex_bytes(wire);
        assert_eq!(decode_uuid(&given_bytes[..given_len]), Ok(id));
        assert_eq!(&buf[..len], &given_bytes[..given_len]);
    }
}

#[test]
fn zero_words_are_omitted_and_the_tail_is_kept() {
    for (msb, lsb, len) in [(0, 0, 0), (7, 0, 9), (0, 7, 9), (7, 7, 18)] {
        let id = UUID::from_words(msb, lsb);
        let mut buf = [0xA5; 20];
        assert_eq!(encode_uuid(&id, &mut buf), Ok(len));
        assert!(buf[len..].iter().all(|b| *b == 0xA5));
        assert_eq!(decode_uuid(&buf[..len]), Ok(id));
    }
}

#[test]
fn protobuf_unknown_fields_and_groups() {
    // Field 3 (varint), field 4 (length-delimited), field 5 (fixed32) and a
    // nested group 6 { 7 { } } around field 1, then field 2.
    let wire: [u8; 43] = [
        0x18, 0x96, 0x01, 0x22, 0x02, 0xaa, 0xbb, 0x2d, 1, 2, 3, 4, // fields 3, 4, 5
        0x33, 0x3b, 0x3c, 0x34, // group 6 { group 7 { } }
        0x09, 1, 0, 0, 0, 0, 0, 0, 0, // field 1
        0x11, 2, 0, 0, 0, 0, 0, 0, 0, // field 2
        0x09, 9, 0, 0, 0, 0, 0, 0, 0, // field 1 again
    ];
    let id = decode_uuid(&wire[..34]).expect("valid");
    assert_eq!((id.msb(), id.lsb()), (1, 2));
    // Last occurrence wins.
    assert_eq!(decode_uuid(&wire).expect("valid").msb(), 9);
    // Empty message: implicit zero words.
    assert_eq!(decode_uuid(&[]).expect("valid").as_u128(), 0);
}

#[test]
fn protobuf_group_depth_bound() {
    let (deep64, n64) = nested_groups(64);
    assert!(decode_uuid(&deep64[..n64]).is_ok());
    let (deep65, n65) = nested_groups(65);
    assert_eq!(
        decode_uuid(&deep65[..n65]),
        Err(DecodeError::GroupDepthExceeded)
    );
    assert_eq!(decode_uuid(&[0x2b; 64]), Err(DecodeError::Malformed));
    assert_eq!(
        decode_uuid(&[0x2b; 65]),
        Err(DecodeError::GroupDepthExceeded)
    );
}

#[test]
fn protobuf_rejections() {
    let bad: [&[u8]; 10] = [
        &[0x08, 0x01],    // field 1 with wire type 0
        &[0x09, 1, 2, 3], // truncated fixed64
        &[0x00],          // field number 0
        &[0x2c],          // unmatched end-group
        &[0x2b, 0x34],    // mismatched end-group
        &[0x2b],          // unterminated group
        &[0x1e],          // wire type 6
        &[0x22, 0x05, 1], // truncated length-delimited body
        &[
            0x18, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02,
        ], // varint overflow
        &[0x12, 0x00],    // field 2 with wire type 2
    ];
    for wire in bad {
        assert_eq!(decode_uuid(wire), Err(DecodeError::Malformed), "{wire:?}");
    }
}

#[test]
fn uprotocol_uuid_validation_rejects_nil_and_non_v7() {
    let valid_v7 = UUID::from_words(0x0000_0000_0001_7000, 0x8010_1010_1010_1a1a);
    let mut buf = [0u8; MAX_UUID_LEN];
    let len = encode_uuid(&valid_v7, &mut buf).expect("fits");
    assert_eq!(decode_uprotocol_uuid(&buf[..len]), Ok(valid_v7));

    // Empty message decodes to UUID::NIL (version 0, variant 0) and must fail uProtocol validation.
    assert_eq!(decode_uprotocol_uuid(&[]), Err(DecodeError::InvalidUuid));

    // Wrong version (v4 with RFC 9562 variant).
    let v4 = UUID::from_words(0x0190_e4c3_1a2b_4c3d, 0x8e4f_5a6b_7c8d_9e0f);
    let len = encode_uuid(&v4, &mut buf).expect("fits");
    assert_eq!(decode_uuid(&buf[..len]), Ok(v4));
    assert_eq!(
        decode_uprotocol_uuid(&buf[..len]),
        Err(DecodeError::InvalidUuid)
    );

    // Wrong variant (v7 with NCS variant 0b11).
    let bad_variant = UUID::from_words(0x0190_e4c3_1a2b_7c3d, 0xce4f_5a6b_7c8d_9e0f);
    let len = encode_uuid(&bad_variant, &mut buf).expect("fits");
    assert_eq!(decode_uuid(&buf[..len]), Ok(bad_variant));
    assert_eq!(
        decode_uprotocol_uuid(&buf[..len]),
        Err(DecodeError::InvalidUuid)
    );

    // Wire errors surface ahead of UUIDv7 validation.
    assert_eq!(
        decode_uprotocol_uuid(&[0x09, 1, 2, 3]),
        Err(DecodeError::Malformed)
    );
    let (deep65, n65) = nested_groups(65);
    assert_eq!(
        decode_uprotocol_uuid(&deep65[..n65]),
        Err(DecodeError::GroupDepthExceeded)
    );
}
