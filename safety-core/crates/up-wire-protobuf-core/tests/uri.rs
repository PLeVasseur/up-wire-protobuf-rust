// SPDX-License-Identifier: Apache-2.0
//! Unit tests for `UUri` protobuf encoding, decoding, and `UriDescriptor`
//! (`Current` and `PackedAdapter`) semantics against `UPProtocol.Spec.Wires.Protobuf`.

use up_core::uri::{AuthorityName, EntityId, UUri, MAX_AUTHORITY_LEN};
use up_wire_protobuf_core::{
    decode_uuri, encode_uuri, encode_uuri_into, DecodeError, EncodeError, UriDescriptor,
    MAX_GROUP_DEPTH, MAX_UURI_LEN,
};

fn raw_uuri(authority: &[u8], type_id: u16, instance_id: u16, major: u8, resource_id: u16) -> UUri {
    let auth = match AuthorityName::from_utf8_bytes(authority) {
        Ok(auth) => auth,
        Err(_) => AuthorityName::empty(),
    };
    assert_eq!(auth.as_bytes(), authority);
    UUri::from_packed_fields(
        auth,
        EntityId::from_parts(type_id, instance_id),
        major,
        resource_id,
    )
}

#[test]
fn descriptor_field_tables_match_spec() {
    for field in 0..=10u32 {
        assert_eq!(
            UriDescriptor::Current.is_known_numeric_field(field),
            matches!(field, 2..=5)
        );
        assert_eq!(
            UriDescriptor::PackedAdapter.is_known_numeric_field(field),
            matches!(field, 2..=4)
        );
    }
    assert_eq!(UriDescriptor::Current.numeric_limit(1), 0);
    assert_eq!(UriDescriptor::Current.numeric_limit(2), 65_536);
    assert_eq!(UriDescriptor::Current.numeric_limit(3), 65_536);
    assert_eq!(UriDescriptor::Current.numeric_limit(4), 256);
    assert_eq!(UriDescriptor::Current.numeric_limit(5), 65_536);
    assert_eq!(UriDescriptor::Current.numeric_limit(6), 0);

    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(1), 0);
    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(2), 1 << 32);
    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(3), 256);
    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(4), 65_536);
    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(5), 0);
    assert_eq!(UriDescriptor::PackedAdapter.numeric_limit(6), 0);
}

#[test]
fn canonical_uuri_round_trips_and_max_len() {
    let empty_zero = raw_uuri(b"", 0, 0, 0, 0);
    assert_eq!(encode_uuri(&empty_zero, &mut []), Ok(0));
    assert_eq!(decode_uuri(UriDescriptor::Current, &[]), Ok(empty_zero));

    // Default elision: explicit empty authority and zero scalars equal empty wire.
    assert_eq!(
        decode_uuri(
            UriDescriptor::Current,
            &[0x0A, 0x00, 0x10, 0x00, 0x18, 0x00, 0x20, 0x00, 0x28, 0x00]
        ),
        Ok(raw_uuri(b"", 0, 0, 0, 0))
    );

    // Exact canonical wire bytes for a typical address.
    let typical = raw_uuri(b"vcu-1", 0x10A, 2, 1, 0x8001);
    let mut out = [0xA5u8; MAX_UURI_LEN];
    let len = encode_uuri_into(&typical, &mut out).expect("encodes");
    let expected: &[u8] = &[
        0x0A, 0x05, b'v', b'c', b'u', b'-', b'1', // field 1: "vcu-1"
        0x10, 0x8A, 0x02, // field 2: 0x10A = 266
        0x18, 0x02, // field 3: 2
        0x20, 0x01, // field 4: 1
        0x28, 0x81, 0x80, 0x02, // field 5: 0x8001 = 32769
    ];
    assert_eq!(&out[..len], expected);
    assert!(out[len..].iter().all(|b| *b == 0xA5));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &out[..len]),
        Ok(typical)
    );

    // Maximum possible encoding: 128-byte UTF-8 authority + all max numeric fields = 146 B.
    let max_auth = [b'a'; MAX_AUTHORITY_LEN];
    let max_uri = raw_uuri(&max_auth, u16::MAX, u16::MAX, u8::MAX, u16::MAX);
    let mut max_buf = [0xA5u8; MAX_UURI_LEN + 4];
    let max_len = encode_uuri(&max_uri, &mut max_buf).expect("fits in MAX_UURI_LEN");
    assert_eq!(max_len, MAX_UURI_LEN);
    assert!(max_buf[max_len..].iter().all(|b| *b == 0xA5));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &max_buf[..max_len]),
        Ok(max_uri.clone())
    );

    // One byte short leaves output completely untouched.
    let mut short = [0xA5u8; MAX_UURI_LEN - 1];
    assert_eq!(
        encode_uuri(&max_uri, &mut short),
        Err(EncodeError::OutputTooSmall)
    );
    assert!(short.iter().all(|b| *b == 0xA5));

    // Wildcard UUri and non-ASCII UTF-8 raw authority round-trip.
    for case in [
        UUri::any(),
        raw_uuri("café.ecu".as_bytes(), 1, 0, 255, 0),
        raw_uuri(b"[2001:db8::1]", 0, 1, 0, 0xFFFF),
    ] {
        let mut buf = [0u8; MAX_UURI_LEN];
        let written = encode_uuri(&case, &mut buf).expect("fits");
        assert_eq!(
            decode_uuri(UriDescriptor::Current, &buf[..written]),
            Ok(case)
        );
    }
}

#[test]
fn descriptor_ambiguity_and_stage5_packed_adapter_vectors() {
    // UPProtocol.Wires.Protobuf.descriptor_ambiguity: identical bytes decode differently.
    let ambiguous = [0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01];
    let cur = decode_uuri(UriDescriptor::Current, &ambiguous).expect("current decodes");
    let packed = decode_uuri(UriDescriptor::PackedAdapter, &ambiguous).expect("packed decodes");
    assert_eq!(cur, raw_uuri(b"", 1, 1, 1, 0));
    assert_eq!(packed, raw_uuri(b"", 1, 0, 1, 1));
    assert_ne!(cur, packed);
    // Stage 5: held tag 2 with zero instance half stays instance 0 (not invented to 1).
    assert!(!packed.is_valid());

    // UPProtocol.Wires.Protobuf.descriptor_absent_authority: missing tag 1 fails PackedAdapter.
    let no_auth = [0x10, 0x01, 0x18, 0x01, 0x20, 0x01];
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &no_auth),
        Ok(raw_uuri(b"", 1, 1, 1, 0))
    );
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &no_auth),
        Err(DecodeError::Malformed)
    );

    // UPProtocol.Wires.Protobuf.ancestor_vectors & ancestor_presence:
    // 0A 00 10 81 80 04 18 01 20 00 => authority "", packed 0x0001_0001 (type 1, inst 1), maj 1, res 0.
    let sealed = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00];
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &sealed),
        Ok(raw_uuri(b"", 1, 1, 1, 0))
    );
    // Missing each required ancestor field (1, 2, 3, or 4) individually fails closed.
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &sealed[2..]),
        Err(DecodeError::Malformed)
    );
    assert_eq!(
        decode_uuri(
            UriDescriptor::PackedAdapter,
            &[0x0A, 0x00, 0x18, 0x01, 0x20, 0x00]
        ),
        Err(DecodeError::Malformed)
    );
    assert_eq!(
        decode_uuri(
            UriDescriptor::PackedAdapter,
            &[0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x20, 0x00]
        ),
        Err(DecodeError::Malformed)
    );
    assert_eq!(
        decode_uuri(
            UriDescriptor::PackedAdapter,
            &[0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01]
        ),
        Err(DecodeError::Malformed)
    );

    // Stage 5: unknown field 5 (0x28 0x00) is skipped under PackedAdapter, and does NOT
    // satisfy omitted required field 4.
    let with_tag5 = [
        0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00, 0x28, 0x00,
    ];
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &with_tag5),
        Ok(raw_uuri(b"", 1, 1, 1, 0))
    );
    let tag5_without_tag4 = [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x28, 0x00];
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &tag5_without_tag4),
        Err(DecodeError::Malformed)
    );
    // Field 5 carrying a 64-bit varint or length-delimited body is skipped under PackedAdapter.
    let with_wide_tag5 = [
        0x0A, 0x03, b'e', b'c', b'u', // field 1
        0x10, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, // field 2: u32::MAX (0xFFFF, 0xFFFF)
        0x18, 0xFF, 0x01, // field 3: 255
        0x20, 0xFF, 0xFF, 0x03, // field 4: 65535
        0x28, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, // field 5: u64::MAX
        0x2A, 0x02, b'h', b'i', // field 5 wire type 2 (unknown!)
    ];
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &with_wide_tag5),
        Ok(raw_uuri(b"ecu", 0xFFFF, 0xFFFF, 0xFF, 0xFFFF))
    );
}

#[test]
fn per_occurrence_width_bounds_current_and_packed_adapter() {
    // Current: exact upper bounds succeed (65535, 65535, 255, 65535).
    let cur_max = [
        0x10, 0xFF, 0xFF, 0x03, // field 2: 65535
        0x18, 0xFF, 0xFF, 0x03, // field 3: 65535
        0x20, 0xFF, 0x01, // field 4: 255
        0x28, 0xFF, 0xFF, 0x03, // field 5: 65535
    ];
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &cur_max),
        Ok(raw_uuri(b"", 65535, 65535, 255, 65535))
    );

    // Current: one past each bound fails with OutOfRange — even when overwritten by a later valid value!
    let current_overwidth: [&[u8]; 8] = [
        &[0x10, 0x80, 0x80, 0x04],             // field 2 = 65536
        &[0x10, 0x80, 0x80, 0x04, 0x10, 0x01], // overwritten field 2
        &[0x18, 0x80, 0x80, 0x04],             // field 3 = 65536
        &[0x18, 0x80, 0x80, 0x04, 0x18, 0x01], // overwritten field 3
        &[0x20, 0x80, 0x02],                   // field 4 = 256
        &[0x20, 0x80, 0x02, 0x20, 0x01],       // overwritten field 4
        &[0x28, 0x80, 0x80, 0x04],             // field 5 = 65536
        &[0x28, 0x80, 0x80, 0x04, 0x28, 0x01], // overwritten field 5
    ];
    for bad in current_overwidth {
        assert_eq!(
            decode_uuri(UriDescriptor::Current, bad),
            Err(DecodeError::OutOfRange),
            "expected Current OutOfRange for {bad:02x?}"
        );
    }

    // PackedAdapter: exact upper bounds succeed (field 2 = 2^32 - 1, field 3 = 255, field 4 = 65535).
    let packed_max = [
        0x0A, 0x00, // field 1: ""
        0x10, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, // field 2: 2^32 - 1
        0x18, 0xFF, 0x01, // field 3: 255
        0x20, 0xFF, 0xFF, 0x03, // field 4: 65535
    ];
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &packed_max),
        Ok(raw_uuri(b"", 65535, 65535, 255, 65535))
    );

    // PackedAdapter: one past each bound fails with OutOfRange — even when overwritten!
    let packed_overwidth: [&[u8]; 6] = [
        // field 2 = 2^32
        &[
            0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x10, 0x18, 0x01, 0x20, 0x01,
        ],
        // overwritten field 2 = 2^32 then 1
        &[
            0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x10, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01,
        ],
        // field 3 = 256
        &[0x0A, 0x00, 0x10, 0x01, 0x18, 0x80, 0x02, 0x20, 0x01],
        // overwritten field 3 = 256 then 1
        &[
            0x0A, 0x00, 0x10, 0x01, 0x18, 0x80, 0x02, 0x18, 0x01, 0x20, 0x01,
        ],
        // field 4 = 65536
        &[0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x80, 0x80, 0x04],
        // overwritten field 4 = 65536 then 1
        &[
            0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x80, 0x80, 0x04, 0x20, 0x01,
        ],
    ];
    for bad in packed_overwidth {
        assert_eq!(
            decode_uuri(UriDescriptor::PackedAdapter, bad),
            Err(DecodeError::OutOfRange),
            "expected PackedAdapter OutOfRange for {bad:02x?}"
        );
    }

    // Non-minimal <= 5-byte varints in range are accepted per `readVar 5`, while 6-byte overlong
    // varints fail with Malformed (matching `readVar 5` returning `none`).
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &[0x10, 0x81, 0x00]),
        Ok(raw_uuri(b"", 1, 0, 0, 0))
    );
    assert_eq!(
        decode_uuri(
            UriDescriptor::Current,
            &[0x10, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]
        ),
        Err(DecodeError::Malformed)
    );
    assert_eq!(
        decode_uuri(
            UriDescriptor::PackedAdapter,
            &[0x0A, 0x00, 0x10, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00, 0x18, 0x00, 0x20, 0x00]
        ),
        Err(DecodeError::Malformed)
    );
}

#[test]
fn unknown_fields_groups_malformed_and_utf8_rejection() {
    // Unknown fields (varint, fixed64, length-delimited, balanced group, fixed32) skipped cleanly.
    let with_unknowns = [
        0x30, 0x96, 0x01, // field 6 varint
        0x39, 1, 2, 3, 4, 5, 6, 7, 8, // field 7 fixed64
        0x42, 0x02, 0xAA, 0xBB, // field 8 length-delimited
        0x4B, 0x53, 0x54, 0x4C, // field 9 group holding field 10 group
        0x5D, 1, 2, 3, 4, // field 11 fixed32
        0x10, 0x07, // field 2 = 7
        0x18, 0x03, // field 3 = 3
    ];
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &with_unknowns),
        Ok(raw_uuri(b"", 7, 3, 0, 0))
    );

    // GD-1 depth bound: 64 nested unknown groups accepted, 65 refused with GroupDepthExceeded.
    let mut depth64 = vec![0x33u8; MAX_GROUP_DEPTH];
    depth64.extend(core::iter::repeat_n(0x34u8, MAX_GROUP_DEPTH));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &depth64),
        Ok(raw_uuri(b"", 0, 0, 0, 0))
    );
    let mut depth65 = vec![0x33u8; MAX_GROUP_DEPTH + 1];
    depth65.extend(core::iter::repeat_n(0x34u8, MAX_GROUP_DEPTH + 1));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &depth65),
        Err(DecodeError::GroupDepthExceeded)
    );

    // Malformed wire inputs: invalid field 0, wrong wire types, truncated varint/block,
    // unclosed/mismatched groups, reserved wire types 6/7.
    let malformed: [&[u8]; 12] = [
        &[0x00],             // field 0
        &[0x08, 0x01],       // field 1 wrong wire type (varint instead of len-delim)
        &[0x0A, 0x05, b'a'], // field 1 truncated block
        &[0x12, 0x00],       // field 2 wrong wire type
        &[0x1A, 0x00],       // field 3 wrong wire type
        &[0x22, 0x00],       // field 4 wrong wire type
        &[0x2A, 0x00],       // field 5 wrong wire type under Current
        &[0x10, 0x80],       // truncated scalar varint
        &[0x33],             // unclosed group
        &[0x34],             // unmatched end-group
        &[0x33, 0x3C],       // mismatched end-group
        &[0x36, 0x00],       // reserved wire type 6
    ];
    for wire in malformed {
        assert_eq!(
            decode_uuri(UriDescriptor::Current, wire),
            Err(DecodeError::Malformed),
            "expected Malformed for {wire:02x?}"
        );
    }

    // Overlong and invalid UTF-8 authority rejection (including overwritten earlier bad UTF-8).
    let bad_utf8: [&[u8]; 7] = [
        &[0x0A, 0x02, 0xC0, 0x80],                         // overlong NUL
        &[0x0A, 0x02, 0xC1, 0xBF],                         // overlong 2-byte
        &[0x0A, 0x03, 0xE0, 0x9F, 0xBF],                   // overlong 3-byte
        &[0x0A, 0x03, 0xED, 0xA0, 0x80],                   // UTF-16 surrogate
        &[0x0A, 0x04, 0xF4, 0x90, 0x80, 0x80],             // > U+10FFFF
        &[0x0A, 0x01, 0x80],                               // lone continuation byte
        &[0x0A, 0x02, 0xC0, 0x80, 0x0A, 0x02, b'o', b'k'], // bad UTF-8 overwritten by valid
    ];
    for wire in bad_utf8 {
        assert_eq!(
            decode_uuri(UriDescriptor::Current, wire),
            Err(DecodeError::Malformed),
            "expected UTF-8 Malformed for {wire:02x?}"
        );
    }
}

#[test]
fn authority_capacity_boundary_and_override_semantics() {
    // 128 bytes succeeds; 129 valid UTF-8 bytes fails with AuthorityTooLong.
    let mut ok128 = vec![0x0A, 0x80, 0x01];
    ok128.extend(core::iter::repeat_n(b'a', MAX_AUTHORITY_LEN));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &ok128)
            .expect("128 bytes fits")
            .authority_bytes()
            .len(),
        MAX_AUTHORITY_LEN
    );

    let mut long129 = vec![0x0A, 0x81, 0x01];
    long129.extend(core::iter::repeat_n(b'a', MAX_AUTHORITY_LEN + 1));
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &long129),
        Err(DecodeError::AuthorityTooLong)
    );

    // A valid 129-byte authority overwritten by a short valid authority decodes cleanly,
    // matching Protobuf.fields? last-value-wins semantics.
    let mut overwritten = long129.clone();
    overwritten.extend_from_slice(&[0x0A, 0x03, b'v', b'c', b'u']);
    assert_eq!(
        decode_uuri(UriDescriptor::Current, &overwritten),
        Ok(raw_uuri(b"vcu", 0, 0, 0, 0))
    );

    // Under PackedAdapter, missing required fields report Malformed before checking
    // the 128-byte authority capacity bound (matching Protobuf.uri? = none).
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &long129),
        Err(DecodeError::Malformed)
    );
    let mut packed_long129 = long129;
    packed_long129.extend_from_slice(&[0x10, 0x01, 0x18, 0x01, 0x20, 0x01]);
    assert_eq!(
        decode_uuri(UriDescriptor::PackedAdapter, &packed_long129),
        Err(DecodeError::AuthorityTooLong)
    );
}
