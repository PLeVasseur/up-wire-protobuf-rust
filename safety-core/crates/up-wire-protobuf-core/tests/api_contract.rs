// SPDX-License-Identifier: Apache-2.0
//! What callers may rely on: traits, sizes, borrowing, redaction and refusals.
//!
//! Most checks here are compile errors, so `cargo test --no-run` finds them.
use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::iter::FusedIterator;
use core::mem::size_of;
use up_core::{
    UAttributes, UAttributesRef, UCode, UMessage, UStatus, UStatusCode, UUri, WireCodec, UUID,
};
use up_wire_protobuf_core::{
    decode_status, decode_uattributes, decode_umessage, decode_uprotocol_uuid, decode_uuid,
    decode_uuri, encode_status, encode_uattributes, encode_umessage, encode_uuid, encode_uuri,
    DecodeError, DecodedAttributes, DecodedMessage, DecodedStatus, EncodeError, GroupStackLimit,
    OwnedMessage, OwnedStatus, ProtobufAttributesCodec, ProtobufMessageCodec, ProtobufStatusCodec,
    ProtobufUUriCodec, ProtobufUuidCodec, StatusDetails, UriDescriptor, VarintError, WireTag,
    WireType, MAX_UURI_LEN, PROTOBUF_WIRE_FORMAT_ID,
};

/// Fails to compile unless each type meets every listed bound.
macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

/// Fails to compile (E0283 or E0790) if the type implements the trait: two
/// blanket impls then apply and `_` is ambiguous.
macro_rules! assert_not_impl {
    ($ty:ty: $bound:path) => {
        const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };
    };
}

/// Fails to compile unless the type is `Copy` and no larger than the budget.
macro_rules! assert_small_copy {
    ($($ty:ty),+ $(,)? => $max_bytes:expr) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= $max_bytes);
            }
            $(check::<$ty>();)+
        };
    };
}

// Every public type is listed here. Rust cannot enumerate them.
assert_impl!(
    WireTag, WireType, VarintError, GroupStackLimit, DecodeError, EncodeError,
    DecodedStatus<'static>, DecodedAttributes<'static>, DecodedMessage<'static>,
    UriDescriptor, ProtobufUuidCodec, ProtobufUUriCodec,
    ProtobufStatusCodec<32>, OwnedStatus<32>,
    ProtobufAttributesCodec<16, 64>, ProtobufMessageCodec<16, 64, 32>,
    OwnedMessage<16, 64, 32>
    => Send + Sync + Debug + PartialEq + Eq
);
assert_impl!(
    WireTag, WireType, VarintError, GroupStackLimit, DecodeError, EncodeError,
    UriDescriptor, ProtobufUuidCodec, ProtobufUUriCodec, ProtobufStatusCodec<32>,
    ProtobufAttributesCodec<16, 64>, ProtobufMessageCodec<16, 64, 32> => Hash
);
assert_impl!(ProtobufUuidCodec => WireCodec<Message = UUID>);
assert_impl!(ProtobufUUriCodec => WireCodec<Message = UUri>);
assert_impl!(ProtobufStatusCodec<32> => WireCodec<Message = OwnedStatus<32>>);
assert_impl!(ProtobufAttributesCodec<16, 64> => WireCodec<Message = UAttributes<16, 64>>);
assert_impl!(ProtobufMessageCodec<16, 64, 32> => WireCodec<Message = OwnedMessage<16, 64, 32>>);
assert_impl!(
    VarintError, GroupStackLimit, DecodeError, EncodeError => Display + Error
);
assert_impl!(
    StatusDetails<'static>
    => Send + Sync + Debug + Clone + ExactSizeIterator<Item = &'static [u8]> + FusedIterator
);
assert_impl!(DecodeError => From<VarintError> + From<GroupStackLimit>);

assert_small_copy!(
    WireTag, WireType, VarintError, GroupStackLimit, DecodeError, EncodeError,
    DecodedStatus<'static>, UriDescriptor, ProtobufUUriCodec,
    ProtobufAttributesCodec<16, 64>, ProtobufMessageCodec<16, 64, 32> => 64
);
// An iterator is a cursor. A silent copy would repeat details.
assert_not_impl!(StatusDetails<'static>: Copy);
// DecodedAttributes/DecodedMessage/OwnedMessage carry large UUri/credential storage; never Copy.
assert_not_impl!(DecodedAttributes<'static>: Copy);
assert_not_impl!(DecodedMessage<'static>: Copy);
assert_not_impl!(OwnedMessage<16, 64, 32>: Copy);

// Exact signatures. The view's lifetime is the input's, so no caller has to
// supply the input a second time.
const _: for<'a> fn(&'a [u8]) -> Result<DecodedStatus<'a>, DecodeError> = decode_status;
const _: fn(&[u8]) -> Result<UUID, DecodeError> = decode_uuid;
const _: fn(&[u8]) -> Result<UUID, DecodeError> = decode_uprotocol_uuid;
const _: fn(UriDescriptor, &[u8]) -> Result<UUri, DecodeError> = decode_uuri;
const _: for<'a> fn(UriDescriptor, &'a [u8]) -> Result<DecodedAttributes<'a>, DecodeError> =
    decode_uattributes;
const _: for<'a> fn(UriDescriptor, &'a [u8]) -> Result<DecodedMessage<'a>, DecodeError> =
    decode_umessage;
const _: () = {
    assert!(PROTOBUF_WIRE_FORMAT_ID.0 == 2);
    assert!(MAX_UURI_LEN == 146);
};
const _: for<'a, 'b, 'c> fn(&'a UStatus<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    encode_status;
const _: for<'a, 'b> fn(&'a UUID, &'b mut [u8]) -> Result<usize, EncodeError> = encode_uuid;
const _: for<'a, 'b> fn(&'a UUri, &'b mut [u8]) -> Result<usize, EncodeError> = encode_uuri;
const _: for<'a, 'b, 'c> fn(&'a UAttributesRef<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    encode_uattributes;
const _: for<'a, 'b, 'c> fn(&'a UMessage<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    encode_umessage;
const _: for<'a, 'b, 'c> fn(&'a UStatus<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    up_wire_protobuf_core::encode_status_into;
const _: for<'a, 'b> fn(&'a UUID, &'b mut [u8]) -> Result<usize, EncodeError> =
    up_wire_protobuf_core::encode_uuid_into;
const _: for<'a, 'b> fn(&'a UUri, &'b mut [u8]) -> Result<usize, EncodeError> =
    up_wire_protobuf_core::encode_uuri_into;
const _: for<'a, 'b, 'c> fn(&'a UAttributesRef<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    up_wire_protobuf_core::encode_uattributes_into;
const _: for<'a, 'b, 'c> fn(&'a UMessage<'b>, &'c mut [u8]) -> Result<usize, EncodeError> =
    up_wire_protobuf_core::encode_umessage_into;
const _: () = {
    assert!(WireTag::new(1, 2).is_some());
    assert!(WireTag::new(0, 2).is_none());
    assert!(WireTag::new(u32::MAX, 2).is_none());
    assert!(WireTag::new(1, 8).is_none());
    assert!(WireTag::from_raw_key(0).is_none());
    assert!(WireTag::from_raw_key(0xffff_ffff).is_some());
};

/// Compiles only if text and details borrow the input rather than the view.
fn parts_outlive_the_view<'a>(
    view: DecodedStatus<'a>,
) -> (Option<&'a str>, Option<&'a [u8]>, StatusDetails<'a>) {
    (view.message(), view.details().next(), view.details())
}

const DETAIL: &[u8] = b"\x0a\x01x";
const BAD_DETAIL: &[u8] = b"\x0a\x01\xff";

#[test]
fn refused_status_encode_leaves_the_destination_untouched() {
    let deep = [[0x2b; 65], [0x2c; 65]].concat();
    // Each bad detail comes last, so everything before it was acceptable.
    let details: [(&[&[u8]], Option<EncodeError>); 4] = [
        (&[DETAIL, b""], None),
        (
            &[BAD_DETAIL],
            Some(EncodeError::InvalidDetail {
                index: 0,
                reason: DecodeError::Malformed,
            }),
        ),
        (
            &[DETAIL, DETAIL, BAD_DETAIL],
            Some(EncodeError::InvalidDetail {
                index: 2,
                reason: DecodeError::Malformed,
            }),
        ),
        (
            &[DETAIL, &deep],
            Some(EncodeError::InvalidDetail {
                index: 1,
                reason: DecodeError::GroupDepthExceeded,
            }),
        ),
    ];
    for code in [0, 5, -1] {
        for message in [None, Some(""), Some("message")] {
            for (details, refusal) in &details {
                let status = UStatus::with_details(UStatusCode::from_raw(code), message, details);
                for size in 0..64 {
                    let mut out = vec![0xA5; size];
                    match (encode_status(&status, &mut out), refusal) {
                        (Ok(length), None) => {
                            let (wire, tail) = out.split_at(length);
                            assert!(decode_status(wire).is_ok());
                            assert!(tail.iter().all(|byte| *byte == 0xA5));
                        }
                        (Err(error), refusal) => {
                            assert_eq!(error, refusal.unwrap_or(EncodeError::OutputTooSmall));
                            assert!(out.iter().all(|byte| *byte == 0xA5), "wrote on {error}");
                        }
                        (Ok(_), Some(error)) => assert_eq!(None, Some(error)),
                    }
                }
            }
        }
    }
}

#[test]
fn refused_uuid_encode_leaves_the_destination_untouched() {
    for (msb, lsb, needed) in [(0, 0, 0), (1, 0, 9), (0, 1, 9), (1, 1, 18)] {
        for size in 0..24 {
            let mut out = vec![0xA5; size];
            let result = encode_uuid(&UUID::from_words(msb, lsb), &mut out);
            let written = if size < needed {
                assert_eq!(result, Err(EncodeError::OutputTooSmall));
                0
            } else {
                assert_eq!(result, Ok(needed));
                needed
            };
            assert!(out.iter().skip(written).all(|byte| *byte == 0xA5));
        }
    }
}

#[test]
fn absent_and_empty_messages_stay_distinct() -> Result<(), DecodeError> {
    let absent = decode_status(b"\x08\x05")?;
    let empty = decode_status(b"\x08\x05\x12\x00")?;
    assert_eq!(absent.message(), None);
    assert_eq!(empty.message(), Some(""));
    assert_ne!(absent, empty);
    Ok(())
}

#[test]
fn view_borrows_its_input() -> Result<(), DecodeError> {
    let input = [0x12, 1, b'm', 0x1a, 3, 0x0a, 1, b'x'];
    let (message, first, details) = parts_outlive_the_view(decode_status(&input)?);
    let (_, text) = input.split_at(2);
    assert!(message.is_some_and(|m| core::ptr::eq(m.as_ptr(), text.as_ptr())));
    let (_, detail) = input.split_at(5);
    assert!(first.is_some_and(|d| core::ptr::eq(d, detail)));
    assert_eq!(details.len(), 1);
    Ok(())
}

#[test]
fn view_equality_compares_values_not_encodings() -> Result<(), DecodeError> {
    let plain = decode_status(b"\x08\x05\x12\x01m\x1a\x03\x0a\x01x")?;
    // Other field order, a replaced code, a non-minimal length, an unknown field.
    let other = decode_status(b"\x20\x07\x08\x01\x1a\x83\x00\x0a\x01x\x12\x01m\x08\x05")?;
    assert_eq!(plain, other);
    for different in [
        &b"\x08\x06\x12\x01m\x1a\x03\x0a\x01x"[..],
        b"\x08\x05\x12\x01n\x1a\x03\x0a\x01x",
        b"\x08\x05\x12\x01m\x1a\x03\x0a\x01y",
        b"\x08\x05\x12\x01m",
    ] {
        assert_ne!(plain, decode_status(different)?);
    }
    Ok(())
}

#[test]
fn debug_prints_no_detail_bytes() -> Result<(), DecodeError> {
    // Two details of equal length with different content.
    let (left, right) = (
        decode_status(b"\x08\x05\x12\x01m\x1a\x03\x0a\x01x")?,
        decode_status(b"\x08\x05\x12\x01m\x1a\x03\x0a\x01y")?,
    );
    assert!(left != right);
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
    assert!(format!("{:?}", left.details()) == format!("{:?}", right.details()));
    assert!(
        format!("{left:?}") == r#"DecodedStatus { code: 5, message: Some("m"), detail_count: 1 }"#
    );
    assert!(format!("{:?}", left.details()) == "StatusDetails { remaining: 1 }");
    Ok(())
}

#[test]
fn errors_display_text_and_name_their_source() {
    fn check<E: Error>(error: E) {
        let text = error.to_string();
        assert!(!text.is_empty());
    }
    check(VarintError::Malformed);
    check(VarintError::OutOfRange);
    check(GroupStackLimit::Malformed);
    check(GroupStackLimit::GroupDepthExceeded);
    check(DecodeError::Malformed);
    check(DecodeError::OutOfRange);
    check(DecodeError::GroupDepthExceeded);
    check(DecodeError::InvalidUuid);
    check(DecodeError::AuthorityTooLong);
    check(EncodeError::OutputTooSmall);
    check(EncodeError::MessageTooLong);
    check(EncodeError::InvalidUtf8);
    check(EncodeError::DetailTooLong { index: 3 });
    let reason = DecodeError::Malformed;
    let error = EncodeError::InvalidDetail { index: 3, reason };
    check(error);
    assert_eq!(
        error.source().map(ToString::to_string),
        Some(reason.to_string())
    );
    assert!(EncodeError::OutputTooSmall.source().is_none());
    for index in [0, 3, 10, usize::MAX] {
        for indexed in [
            EncodeError::DetailTooLong { index },
            EncodeError::InvalidDetail { index, reason },
        ] {
            check(indexed);
            let text = indexed.to_string();
            assert!(text.ends_with(&format!(" at index {index}")));
        }
    }
    assert_eq!(
        DecodeError::Malformed.to_status_code(),
        UStatusCode::INVALID_ARGUMENT
    );
    assert_eq!(
        DecodeError::InvalidUuid.to_status_code(),
        UStatusCode::INVALID_ARGUMENT
    );
    assert_eq!(
        DecodeError::AuthorityTooLong.to_status_code(),
        UStatusCode::INVALID_ARGUMENT
    );
    assert_eq!(
        DecodeError::OutOfRange.to_status_code(),
        UStatusCode::OUT_OF_RANGE
    );
    assert_eq!(
        DecodeError::GroupDepthExceeded.to_status_code(),
        UStatusCode::RESOURCE_EXHAUSTED
    );
    assert_eq!(
        EncodeError::OutputTooSmall.to_status_code(),
        UStatusCode::RESOURCE_EXHAUSTED
    );
    assert_eq!(
        EncodeError::MessageTooLong.to_status_code(),
        UStatusCode::OUT_OF_RANGE
    );
    assert_eq!(
        EncodeError::InvalidUtf8.to_status_code(),
        UStatusCode::INVALID_ARGUMENT
    );
    assert_eq!(
        EncodeError::DetailTooLong { index: 0 }.to_status_code(),
        UStatusCode::OUT_OF_RANGE
    );
    assert_eq!(
        EncodeError::InvalidDetail {
            index: 0,
            reason: DecodeError::GroupDepthExceeded,
        }
        .to_status_code(),
        UStatusCode::RESOURCE_EXHAUSTED
    );
}

#[test]
fn primitive_errors_convert() {
    assert_eq!(
        DecodeError::from(VarintError::Malformed),
        DecodeError::Malformed
    );
    assert_eq!(
        DecodeError::from(VarintError::OutOfRange),
        DecodeError::OutOfRange
    );
    assert_eq!(
        DecodeError::from(GroupStackLimit::Malformed),
        DecodeError::Malformed
    );
    assert_eq!(
        DecodeError::from(GroupStackLimit::GroupDepthExceeded),
        DecodeError::GroupDepthExceeded
    );
}

#[test]
fn canonical_codes_need_no_conversion_by_hand() -> Result<(), DecodeError> {
    assert_eq!(decode_status(b"\x08\x05")?.code(), UCode::NotFound.into());
    Ok(())
}

#[test]
fn debug_redacts_credentials_in_attributes_and_messages() -> Result<(), DecodeError> {
    // Two tokens of different lengths and contents must render identically in Debug.
    let short_tok = decode_uattributes(UriDescriptor::Current, b"\x52\x03abc")?;
    let long_tok = decode_uattributes(UriDescriptor::Current, b"\x52\x0fsuper-secret-99")?;
    assert_ne!(short_tok, long_tok);
    let d1 = format!("{short_tok:?}");
    let d2 = format!("{long_tok:?}");
    assert_eq!(d1, d2);
    assert!(!d1.contains("abc"));
    assert!(!d1.contains("super-secret-99"));
    assert!(d1.contains("<redacted>"));

    let msg1 = decode_umessage(UriDescriptor::Current, b"\x0A\x05\x52\x03abc\x12\x02hi")?;
    let msg2 = decode_umessage(
        UriDescriptor::Current,
        b"\x0A\x11\x52\x0fsuper-secret-99\x12\x02hi",
    )?;
    assert_eq!(format!("{msg1:?}"), format!("{msg2:?}"));
    assert!(!format!("{msg2:?}").contains("super-secret-99"));

    let mut owned1 = OwnedMessage::<32, 0, 8>::EMPTY;
    let mut owned2 = OwnedMessage::<32, 0, 8>::EMPTY;
    owned1
        .copy_from_umessage(&msg1.as_umessage().expect("valid"))
        .expect("fits");
    owned2
        .copy_from_umessage(&msg2.as_umessage().expect("valid"))
        .expect("fits");
    assert_eq!(format!("{owned1:?}"), format!("{owned2:?}"));
    assert!(!format!("{owned2:?}").contains("super-secret-99"));
    Ok(())
}
