// SPDX-License-Identifier: Apache-2.0
//! `UStatus` protobuf codec tests over the up-core types.
#![allow(
    clippy::arithmetic_side_effects,
    clippy::expect_used,
    clippy::indexing_slicing
)]

use up_core::{UCode, UStatus, UStatusCode};
use up_wire_protobuf_core::{decode_status, encode_status, DecodeError, EncodeError};

/// An `Any` envelope with type URL `url` and value `value`.
fn any(url: &[u8], value: &[u8], out: &mut [u8; 64]) -> usize {
    let mut n = 0;
    out[n] = 0x0a;
    out[n + 1] = u8::try_from(url.len()).expect("short url");
    n += 2;
    out[n..n + url.len()].copy_from_slice(url);
    n += url.len();
    out[n] = 0x12;
    out[n + 1] = u8::try_from(value.len()).expect("short value");
    n += 2;
    out[n..n + value.len()].copy_from_slice(value);
    n + value.len()
}

#[test]
fn round_trip_every_canonical_code_and_open_codes() {
    let mut codes = [0i32; 23];
    for (i, slot) in codes.iter_mut().enumerate().take(17) {
        *slot = i32::try_from(i).expect("0..17 fits i32");
    }
    codes[17..].copy_from_slice(&[-1, i32::MIN, i32::MAX, 17, 1000, -16]);
    for raw in codes {
        let status = UStatus::from_raw(raw, Some("m"));
        let mut out = [0u8; 32];
        let n = encode_status(&status, &mut out).expect("fits");
        let fields = decode_status(&out[..n]).expect("valid");
        assert_eq!(fields.code(), UStatusCode::from_raw(raw));
        assert_eq!(fields.code().canonical_code(), UCode::from_i32(raw));
        assert_eq!(fields.message(), Some("m"));
        assert_eq!(fields.detail_count(), 0);
        // Negative codes take the ten-byte sign-extended varint.
        let code_len = match raw {
            0 => 0,
            r if r < 0 => 11,
            r => {
                let bits = 32 - usize::try_from(r.unsigned_abs().leading_zeros()).expect("<= 32");
                1 + bits.div_ceil(7).max(1)
            }
        };
        assert_eq!(n, code_len + 3);
    }
}

#[test]
fn details_are_validated_counted_and_selected() {
    let (mut a, mut b) = ([0u8; 64], [0u8; 64]);
    let na = any(b"type.googleapis.com/a", &[1, 2, 3], &mut a);
    let nb = any(b"b", &[], &mut b);
    let details = [&a[..na], &b[..nb]];
    let code = UStatusCode::from_code(UCode::Aborted);
    let status = UStatus::with_details(code, None, &details);
    let mut out = [0u8; 128];
    let n = encode_status(&status, &mut out).expect("fits");
    let view = decode_status(&out[..n]).expect("valid");
    assert_eq!(view.detail_count(), 2);
    assert_eq!(view.message(), None);
    let mut seen = view.details();
    assert_eq!(seen.len(), 2);
    assert_eq!(seen.next(), Some(details[0]));
    assert_eq!(seen.size_hint(), (1, Some(1)));
    assert_eq!(seen.next(), Some(details[1]));
    assert_eq!((seen.next(), seen.next()), (None, None));
    let mut slots = [&[][..]; 2];
    assert_eq!(view.to_status(&mut slots), Some(status));
}

/// Details are found between every other kind of field, and the text of a
/// nested message is never mistaken for a detail.
#[test]
fn details_are_found_between_other_fields() {
    let wire = [
        0x20, 0x96, 0x01, // unknown varint 4
        0x1a, 2, 0x12, 0, // detail
        0x12, 3, 0x1a, 1, b'z', // message whose text looks like a detail
        0x29, 0x1a, 1, 0, 0, 0, 0, 0, 0, // unknown fixed64 5
        0x1a, 0, // empty detail
        0x35, 0x1a, 0, 0, 0, // unknown fixed32 6
        0x3b, 0x1a, 1, 0, 0x3c, // unknown group 7 holding a field 3
        0x08, 5, // code
        0x1a, 3, 0x0a, 1, b'x', // detail
        0x20, 1, // unknown varint 4
    ];
    let view = decode_status(&wire).expect("valid");
    assert_eq!(view.message(), Some("\u{1a}\u{1}z"));
    assert_eq!(view.detail_count(), 3);
    assert!(view.details().eq([&[0x12, 0][..], &[], b"\x0a\x01x"]));
}

#[test]
fn last_code_and_message_win_and_unknown_fields_are_skipped() {
    // code 5, message "a", unknown group 9 { varint }, code 7, message "bc".
    let wire = [
        0x08, 5, 0x12, 1, b'a', 0x4b, 0x08, 1, 0x4c, 0x08, 7, 0x12, 2, b'b', b'c',
    ];
    let fields = decode_status(&wire).expect("valid");
    assert_eq!(fields.code().raw_code(), 7);
    assert_eq!(fields.message(), Some("bc"));
    // A present empty message is kept.
    let mut out = [0u8; 8];
    let n = encode_status(&UStatus::with_message(UCode::Ok, ""), &mut out).expect("fits");
    assert_eq!(&out[..n], &[0x12, 0]);
}

#[test]
fn decoder_rejections() {
    let malformed: [&[u8]; 10] = [
        &[0x08],                                     // truncated code
        &[0x0a, 0x00],                               // code with wire type 2
        &[0x12, 0x01, 0xff],                         // invalid UTF-8 message
        &[0x12, 0x02, 0xc0, 0x80],                   // overlong NUL
        &[0x12, 0x03, 0xed, 0xa0, 0x80],             // surrogate
        &[0x12, 4, 0xf4, 0x90, 0x80, 0x80],          // U+110000
        &[0x1a, 6, 0x0a, 4, 0xf4, 0x90, 0x80, 0x80], // same invalid type URL
        &[0x1a, 0x02, 0x0a, 0x05],                   // detail with a truncated type URL
        &[0x1a, 0x01, 0x10],                         // detail value with wire type 0
        &[0x1a, 0x00, 0x0c],                         // unmatched end-group after a detail
    ];
    for wire in malformed {
        assert_eq!(decode_status(wire), Err(DecodeError::Malformed), "{wire:?}");
    }
    let max = decode_status(&[0x12, 4, 0xf4, 0x8f, 0xbf, 0xbf]).expect("U+10FFFF");
    assert_eq!(max.message(), Some("\u{10ffff}"));
    // A complete varint between 2^31 and 2^64 - 2^31 is not an `int32`.
    let out_of_range = [0x08, 0x80, 0x80, 0x80, 0x80, 0x10];
    assert_eq!(decode_status(&out_of_range), Err(DecodeError::OutOfRange));
    for wire in [
        &b"\x08\x80\x80\x80\x80\x08"[..],
        b"\x08\xff\xff\xff\xff\x0f",
        b"\x08\xff\xff\xff\xff\xf7\xff\xff\xff\xff\x01",
    ] {
        assert_eq!(decode_status(wire), Err(DecodeError::OutOfRange));
    }
    // 65 nested unknown groups inside a detail exceed GD-1.
    let mut deep = [0u8; 140];
    deep[0] = 0x1a;
    deep[1] = 130;
    deep[2] = 1;
    for slot in deep[3..68].iter_mut() {
        *slot = 0x2b;
    }
    for slot in deep[68..133].iter_mut() {
        *slot = 0x2c;
    }
    assert_eq!(
        decode_status(&deep[..133]),
        Err(DecodeError::GroupDepthExceeded)
    );
}

/// A failing tail means no view, even when earlier details are valid.
#[test]
fn no_detail_is_visible_when_a_later_one_is_invalid() {
    let wire = b"\x1a\x02\x12\x00\x1a\x03\x0a\x01x\x1a\x01\x0a";
    assert!(decode_status(&wire[..9]).is_ok());
    assert_eq!(decode_status(wire), Err(DecodeError::Malformed));
}

#[test]
fn encoder_refusals() {
    let bad: &[u8] = &[0x0a, 0x01, 0xff];
    let details = [bad];
    let status = UStatus::with_details(UStatusCode::from_raw(0), None, &details);
    let invalid = EncodeError::InvalidDetail {
        index: 0,
        reason: DecodeError::Malformed,
    };
    // Invalid data is reported before missing space: a larger buffer would not help.
    assert_eq!(encode_status(&status, &mut []), Err(invalid));
    assert_eq!(encode_status(&status, &mut [0; 16]), Err(invalid));
    let status = UStatus::with_message(UCode::NotFound, "too long");
    assert_eq!(
        encode_status(&status, &mut [0; 11]),
        Err(EncodeError::OutputTooSmall)
    );
    assert_eq!(encode_status(&status, &mut [0; 12]), Ok(12));
}

#[test]
fn converted_status_equality_scales() {
    for n in [0usize, 300, 4096] {
        let mut wire = vec![0x12, 1, b'x'];
        for _ in 0..n {
            wire.extend_from_slice(&[0x1a, 0]);
        }
        let view = decode_status(&wire).expect("flat valid details");
        let mut slots: Vec<&[u8]> = vec![b"unchanged"; n];
        let got = view.to_status(&mut slots).expect("exact slot count");
        let mut expected: Vec<&[u8]> = vec![b""; n];
        let code = UStatusCode::from_raw(0);
        assert!(got == UStatus::with_details(code, Some("x"), &expected));
        if let Some(last) = expected.last_mut() {
            *last = b"\x12\x00";
            assert!(got != UStatus::with_details(code, Some("x"), &expected));
            let _ = expected.pop();
        } else {
            expected.push(b"");
        }
        assert!(got != UStatus::with_details(code, Some("x"), &expected));
        if n > 0 {
            let mut short: Vec<&[u8]> = vec![b"unchanged"; n - 1];
            assert!(view.to_status(&mut short).is_none());
            assert!(short.iter().all(|d| *d == b"unchanged"));
        }
    }
}
