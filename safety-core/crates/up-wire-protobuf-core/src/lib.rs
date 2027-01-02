// SPDX-License-Identifier: Apache-2.0
//! Bounded, allocation-free protobuf codecs for the `up-core` types.
//!
//! [`encode_status`] and [`decode_status`] convert [`up_core::UStatus`],
//! [`encode_uuid`] and [`decode_uuid`] convert [`up_core::UUID`],
//! [`decode_uprotocol_uuid`] enforces RFC 9562 UUIDv7 validation,
//! [`encode_uuri`] and [`decode_uuri`] convert [`up_core::UUri`] under an
//! explicit [`UriDescriptor`], [`encode_uattributes`] / [`decode_uattributes`]
//! and [`encode_umessage`] / [`decode_umessage`] convert
//! [`up_core::UAttributesRef`] and [`up_core::UMessage`], and
//! [`ProtobufUuidCodec`] / [`ProtobufUUriCodec`] / [`ProtobufStatusCodec`] /
//! [`ProtobufAttributesCodec`] / [`ProtobufMessageCodec`] implement
//! [`up_core::WireCodec`] under [`PROTOBUF_WIRE_FORMAT_ID`] (`WireFormatId(2)`).
//!
//! ```
//! use up_core::{UCode, UStatus};
//! use up_wire_protobuf_core::{decode_status, encode_status_into};
//!
//! let mut out = [0; 32];
//! let length = encode_status_into(&UStatus::with_message(UCode::NotFound, "gone"), &mut out)?;
//!
//! let view = decode_status(&out[..length])?;
//! assert_eq!(view.code().canonical_code(), Some(UCode::NotFound));
//! assert_eq!(view.message(), Some("gone"));
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
//!
//! A message decoder treats its whole input as one message. An encoder checks
//! everything before its first write, so the output is unchanged on an error.
//!
//! # Wire primitives
//!
//! Readers start at the first byte and report exactly how many bytes they
//! consumed. [`varint::read_varint`] and [`varint::read_varint_at_most_five_bytes`]
//! match `UPProtocol.Wires.Protobuf.{readU64, readVar 5}` strictly (accepting
//! non-minimal varints up to their byte limit). [`varint::read_canonical_varint`]
//! and [`varint::read_canonical_uint32`] reject non-minimal encodings.
//! Writers always emit minimal varints.
//!
//! A typical unknown-field reader calls [`tag::read_tag`] first, then passes
//! the remaining slice, field number and low three bits to [`skip::skip_field`].
//! A closing key belongs to its surrounding group and cannot be skipped on
//! its own. For resource accounting a group starts at depth one.
//!
//! No reader allocates or recursively descends into a group. A caller can
//! distinguish malformed input from the local depth limit and must reject
//! either failure without advancing the cursor.
//!
//! ```
//! use up_wire_protobuf_core::{skip_field, read_tag};
//!
//! // Field 1 (varint 150), then field 2 (length-delimited "hi").
//! let message = [0x08, 0x96, 0x01, 0x12, 0x02, b'h', b'i'];
//! let mut offset = 0;
//! let mut fields = 0;
//! while let Some(rest) = message.get(offset..).filter(|rest| !rest.is_empty()) {
//!     let (key, key_len) = read_tag(rest).expect("valid key");
//!     let body = &rest[key_len..];
//!     let body_len = skip_field(key.field_number(), key.wire_type(), body).expect("valid body");
//!     offset += key_len + body_len;
//!     fields += 1;
//! }
//! assert_eq!((offset, fields), (message.len(), 2));
//! ```
//!
//! # Dependencies and proofs
//!
//! The crate depends one way on `up-core`, the wire-format-agnostic safety core
//! of `up-rust`. `up-core` knows no wire format.
//!
//! The Lean proofs cover every codec, iterator body, manual equality impl,
//! conversion, and wire primitive extracted by Charon directly against pinned
//! `up-spec-lean4` `v0.12.1` (`UPProtocol.Spec.Wires.Protobuf`), on 32-bit and
//! 64-bit targets. `--cfg charon` excludes `core::fmt`, `core::error::Error`,
//! and `core::hash::Hash` impls, derived `PartialEq` and `Eq` impls on
//! [`GroupStackLimit`], [`DecodeError`], [`EncodeError`], [`VarintError`],
//! [`WireTag`], and [`WireType`], and the `Iterator` forwarding impls on
//! [`StatusDetails`] (whose `next_item` and `size_hint_bounds` methods are
//! extracted and proved).
//!
//! PRODUCTION = NO-GO. SILICON_QUALIFICATION = NO-GO. ASIL-B = NO-GO.
//! QEMU_EMULATED_ONLY. PRODUCT_QUALIFICATION_PASS = false.
#![no_std]
#![forbid(unsafe_code)]
// `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

#[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
compile_error!("up-wire-protobuf-core supports only 32-bit and 64-bit targets");

mod attributes;
mod codec;
mod message;
pub mod skip;
mod status;
pub mod tag;
mod uri;
mod uuid;
pub mod varint;

pub use attributes::{
    decode_uattributes, decode_umessage, encode_uattributes,
    encode_uattributes as encode_uattributes_into, encode_umessage,
    encode_umessage as encode_umessage_into, DecodedAttributes, DecodedMessage,
};
pub use codec::{
    OwnedMessage, OwnedStatus, ProtobufAttributesCodec, ProtobufMessageCodec, ProtobufStatusCodec,
    ProtobufUUriCodec, ProtobufUuidCodec, PROTOBUF_WIRE_FORMAT_ID,
};
pub use message::{DecodeError, EncodeError};
pub use skip::{skip_field, skip_group, GroupStackLimit, MAX_GROUP_DEPTH};
pub use status::{
    decode_status, encode_status, encode_status as encode_status_into, DecodedStatus, StatusDetails,
};
pub use tag::{is_valid_field_key, read_tag, WireTag, WireType, MAX_FIELD};
pub use uri::{
    decode_uuri, encode_uuri, encode_uuri as encode_uuri_into, UriDescriptor, MAX_UURI_LEN,
};
pub use uuid::{
    decode_uprotocol_uuid, decode_uuid, encode_uuid, encode_uuid as encode_uuid_into, MAX_UUID_LEN,
};
pub use varint::{
    read_canonical_uint32, read_canonical_varint, read_length_delimited, read_uint32, read_varint,
    read_varint_at_most_five_bytes, write_varint, VarintError,
};
