// SPDX-License-Identifier: Apache-2.0
//! Public API boundary and cursor tests.
use up_wire_protobuf_core::{
    skip::{skip_field, skip_group, GroupStackLimit::*},
    tag::{is_valid_field_key, read_tag, WireTag, WireType},
    varint::*,
};

#[test]
fn shortest_encoding_and_zero_padding() {
    for (value, size) in [
        (0, 1),
        (127, 1),
        (128, 2),
        (16_383, 2),
        (16_384, 3),
        (u64::from(u32::MAX), 5),
        ((1 << 63) - 1, 9),
        (1 << 63, 10),
        (u64::MAX, 10),
    ] {
        let (encoded, count) = write_varint(value);
        assert_eq!(count, size);
        assert!(encoded.iter().skip(size).all(|b| *b == 0));
        assert_eq!(read_varint(&encoded), Some((value, size)));
    }
    assert_eq!(write_varint(300), ([172, 2, 0, 0, 0, 0, 0, 0, 0, 0], 2));
}

#[test]
fn overlong_or_unterminated() {
    assert_eq!(read_varint(&[]), None);
    assert_eq!(read_varint(&[128, 0, 7]), Some((0, 2)));
    assert_eq!(read_varint(&[128; 10]), None);
    assert_eq!(
        read_varint(&[255, 255, 255, 255, 255, 255, 255, 255, 255, 2]),
        None
    );
    assert_eq!(
        read_varint(&[128, 128, 128, 128, 128, 128, 128, 128, 128, 0]),
        Some((0, 10))
    );
    assert_eq!(
        read_varint_at_most_five_bytes(&[128, 128, 128, 128, 128, 1]),
        None
    );
}

#[test]
fn canonical_varint_rejects_overlong_and_overflowing() {
    for value in [
        0u64,
        1,
        127,
        128,
        150,
        16_383,
        16_384,
        u64::from(u32::MAX),
        (1u64 << 63) - 1,
        1u64 << 63,
        u64::MAX,
    ] {
        let (encoded, len) = write_varint(value);
        assert_eq!(read_canonical_varint(&encoded), Some((value, len)));
    }
    // Non-minimal encodings are rejected.
    for overlong in [
        &[0x80, 0x00][..],
        &[0x81, 0x00],
        &[0x96, 0x81, 0x00],
        &[0x80, 0x80, 0x80, 0x80, 0x00],
        &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00],
    ] {
        assert_eq!(read_canonical_varint(overlong), None, "{overlong:?}");
    }
    // Unterminated and 10th-byte overflow are rejected.
    assert_eq!(read_canonical_varint(&[]), None);
    assert_eq!(read_canonical_varint(&[0x80; 10]), None);
    assert_eq!(
        read_canonical_varint(&[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]),
        None
    );

    // Canonical uint32 checks both canonical minimality and 32-bit width.
    assert_eq!(read_canonical_uint32(&[0x00]), Ok((0, 1)));
    assert_eq!(
        read_canonical_uint32(&[0xff, 0xff, 0xff, 0xff, 0x0f]),
        Ok((u32::MAX, 5))
    );
    assert_eq!(
        read_canonical_uint32(&[0x80, 0x00]),
        Err(VarintError::Malformed)
    );
    assert_eq!(
        read_canonical_uint32(&[0x80, 0x80, 0x80, 0x80, 0x00]),
        Err(VarintError::Malformed)
    );
    assert_eq!(
        read_canonical_uint32(&[0x80, 0x80, 0x80, 0x80, 0x10]),
        Err(VarintError::OutOfRange)
    );
    assert_eq!(read_canonical_uint32(&[0x80]), Err(VarintError::Malformed));
}

#[test]
fn five_groups_are_not_a_width_check() {
    assert_eq!(
        read_varint_at_most_five_bytes(&[255, 255, 255, 255, 127]),
        Some(((1 << 35) - 1, 5))
    );
    assert!(matches!(
        read_uint32(&[255, 255, 255, 255, 15]),
        Ok((u32::MAX, 5))
    ));
    assert!(matches!(
        read_uint32(&[128, 128, 128, 128, 16]),
        Err(VarintError::OutOfRange)
    ));
    assert!(matches!(
        read_uint32(&[128, 128]),
        Err(VarintError::Malformed)
    ));
}

#[test]
fn number_validation_and_wire_codes() {
    assert!(!is_valid_field_key(7));
    assert!(is_valid_field_key(8));
    assert!(is_valid_field_key(0xffff_ffff));
    assert!(!is_valid_field_key(0x1_0000_0000));
    for key in 8..=15 {
        assert_eq!(
            read_tag(&[key, 0]).map(|(tag, n)| (
                tag.field_number(),
                tag.wire_type(),
                tag.raw_key(),
                n
            )),
            Some((1, key & 7, u64::from(key), 1))
        );
    }
    assert!(read_tag(&[128, 128, 128, 128, 16]).is_none());
    assert!(read_tag(&[7]).is_none());
    for raw in 0..=255 {
        assert_eq!(
            WireType::from_raw(raw).map(WireType::as_raw),
            (raw < 6).then_some(raw)
        );
    }
    for field in [1, 63, (1 << 29) - 1] {
        for code in 0..=7 {
            let raw = 8 * u64::from(field) + u64::from(code);
            let (bytes, _) = write_varint(raw);
            for key in [
                WireTag::new(field, code),
                WireTag::from_raw_key(raw),
                read_tag(&bytes).map(|(key, _)| key),
            ] {
                assert_eq!(
                    key.map(|k| (k.field_number(), k.wire_type(), k.raw_key())),
                    Some((field, code, raw))
                );
            }
        }
    }
    for field in [0, 1 << 29, u32::MAX] {
        assert!(WireTag::new(field, 0).is_none());
    }
    for code in [8, 255] {
        assert!(WireTag::new(1, code).is_none());
    }
    for raw in [0, 7, 1 << 32, u64::MAX] {
        assert!(WireTag::from_raw_key(raw).is_none());
    }
}

#[test]
fn length_must_fit_and_empty_is_present() {
    assert_eq!(read_length_delimited(&[128, 0, 9]), Some((2, 0)));
    assert_eq!(read_length_delimited(&[2, 44, 44]), Some((1, 2)));
    assert_eq!(read_length_delimited(&[2, 44]), None);
    assert_eq!(read_length_delimited(&[128, 128, 128, 128, 8]), None);
}

#[test]
fn unknown_fields_preserve_suffix() {
    assert!(matches!(skip_field(1, 0, &[128, 1, 7]), Ok(2)));
    assert!(matches!(skip_field(1, 1, &[0; 9]), Ok(8)));
    assert!(matches!(skip_field(1, 2, &[2, 44, 44, 7]), Ok(3)));
    assert!(matches!(skip_field(1, 5, &[0; 5]), Ok(4)));
    for code in [4, 6, 7, 8, 255] {
        assert!(matches!(skip_field(1, code, &[0; 9]), Err(Malformed)));
    }
}

#[test]
fn mixed_group_bodies_and_siblings() {
    let body = [
        8, 128, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 44, 13, 0, 0, 0, 0, 11, 12, 19, 20, 44, 0,
    ];
    assert!(matches!(skip_group(5, &body), Ok(25)));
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
        assert!(matches!(skip_group(5, input), Err(Malformed)));
    }
}

#[test]
fn depth_is_simultaneous_and_counts_outer() {
    let mut body = [44; 127];
    if let Some(starts) = body.get_mut(..63) {
        starts.fill(43);
    }
    assert!(matches!(skip_field(5, 3, &body), Ok(127)));
    let mut deeper = [44; 129];
    if let Some(starts) = deeper.get_mut(..64) {
        starts.fill(43);
    }
    assert!(matches!(skip_field(5, 3, &deeper), Err(GroupDepthExceeded)));
    assert!(matches!(skip_group(5, &[43; 64]), Err(GroupDepthExceeded)));
    assert!(matches!(skip_group(5, &[43; 63]), Err(Malformed)));
    let mut siblings = [11, 12].repeat(130);
    siblings.push(44);
    assert!(matches!(skip_group(5, &siblings), Ok(261)));
}
