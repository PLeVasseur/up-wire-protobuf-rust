// SPDX-License-Identifier: Apache-2.0
//! Caller workflows: five downstream callers, kept as a permanent regression suite.
//!
//! Public imports only. The API contract is in `api_contract.rs`.
use std::collections::BTreeMap;
use up_core::{UCode, UStatus, UStatusCode, UUID};
use up_wire_protobuf_core::{
    decode_status, decode_uuid, encode_status, encode_uuid, DecodeError, DecodedStatus,
    EncodeError, MAX_UUID_LEN,
};

type Outcome = Result<(), Box<dyn core::error::Error>>;

/// 1. Normal use: send a status and a UUID, then read both back.
#[test]
fn normal_use() -> Outcome {
    let mut out = [0; 64];
    let length = encode_status(&UStatus::with_message(UCode::NotFound, "gone"), &mut out)?;
    let (wire, _unused) = out.split_at(length);
    let view = decode_status(wire)?;
    assert_eq!(view.code().canonical_code(), Some(UCode::NotFound));
    assert_eq!(view.message(), Some("gone"));

    let id = UUID::from_words(0x0193_0000_0000_7000, 0x8000_0000_0000_0001);
    let mut out = [0; MAX_UUID_LEN];
    let length = encode_uuid(&id, &mut out)?;
    let (wire, _unused) = out.split_at(length);
    assert_eq!(decode_uuid(wire)?, id);
    Ok(())
}

/// 2. Refusal: a short buffer and a bad detail are different errors, the buffer
///    is untouched, and the retry works.
#[test]
fn refusal_then_retry() {
    let good: &[u8] = b"\x0a\x01x";
    let status = UStatus::with_details(
        UCode::Internal.into(),
        Some("m"),
        core::slice::from_ref(&good),
    );
    let mut out = [0xA5; 10];
    let (short, _rest) = out.split_at_mut(9);
    assert_eq!(
        encode_status(&status, short),
        Err(EncodeError::OutputTooSmall)
    );
    assert_eq!(out, [0xA5; 10]);

    let details: &[&[u8]] = &[good, b"\x0a\x01\xff"];
    let bad = UStatus::with_details(UCode::Internal.into(), Some("m"), details);
    assert_eq!(
        encode_status(&bad, &mut out),
        Err(EncodeError::InvalidDetail {
            index: 1,
            reason: DecodeError::Malformed
        })
    );
    assert_eq!(out, [0xA5; 10]);

    assert_eq!(encode_status(&status, &mut out), Ok(10));
}

/// 3. Other capacities: the caller chooses every buffer, including none at all,
///    and the number of details it can hold.
#[test]
fn other_capacities() -> Outcome {
    assert_eq!(encode_status(&UStatus::success(), &mut []), Ok(0));
    assert_eq!(encode_uuid(&UUID::from_words(0, 0), &mut []), Ok(0));
    assert_eq!(
        encode_uuid(&UUID::from_words(0, 1), &mut []),
        Err(EncodeError::OutputTooSmall)
    );

    let many = [&b"\x12\x00"[..]; 300];
    let status = UStatus::with_details(UStatusCode::from_raw(99), None, &many);
    let mut out = vec![0; 1202];
    assert_eq!(encode_status(&status, &mut out), Ok(1202));
    let view = decode_status(&out)?;
    let mut slots = [&[][..]; 300];
    assert_eq!(view.to_status(&mut slots), Some(status));
    let mut few = [&[][..]; 299];
    assert_eq!(view.to_status(&mut few), None);
    Ok(())
}

/// 4. Presence: an absent message and an empty message stay different.
#[test]
fn absent_is_not_empty() -> Outcome {
    for message in [None, Some(""), Some("é")] {
        let mut out = [0; 8];
        let length = encode_status(&UStatus::from_raw(0, message), &mut out)?;
        let (wire, _unused) = out.split_at(length);
        assert_eq!(decode_status(wire)?.message(), message);
    }
    Ok(())
}

/// 5. Downstream composition: `?` into another error, views returned from a
///    helper without passing the input again, a decoded value as a map key, and
///    text that outlives the view.
#[test]
fn downstream_composition() -> Outcome {
    #[derive(Debug)]
    enum Refused {
        Decode(DecodeError),
        NoText,
    }
    impl From<DecodeError> for Refused {
        fn from(error: DecodeError) -> Self {
            Self::Decode(error)
        }
    }
    fn text(wire: &[u8]) -> Result<&str, Refused> {
        decode_status(wire)?.message().ok_or(Refused::NoText)
    }
    fn index<'a>(
        replies: &[(&[u8], &'a [u8])],
    ) -> Result<BTreeMap<UUID, DecodedStatus<'a>>, DecodeError> {
        let mut map = BTreeMap::new();
        for (id, status) in replies {
            map.insert(decode_uuid(id)?, decode_status(status)?);
        }
        Ok(map)
    }

    assert!(matches!(text(b"\x12\x02ok"), Ok("ok")));
    assert!(matches!(text(b"\x08\x05"), Err(Refused::NoText)));
    assert!(matches!(
        text(b"\x12\x01\xff"),
        Err(Refused::Decode(DecodeError::Malformed))
    ));

    let id = [0x11, 2, 0, 0, 0, 0, 0, 0, 0];
    let map = index(&[(&id, b"\x1a\x02\x12\x00\x1a\x03\x0a\x01x")])?;
    let view = map.get(&UUID::from_words(0, 2)).ok_or("missing")?;
    let details: Vec<&[u8]> = view.details().collect();
    assert_eq!(details, [&b"\x12\x00"[..], b"\x0a\x01x"]);
    Ok(())
}
