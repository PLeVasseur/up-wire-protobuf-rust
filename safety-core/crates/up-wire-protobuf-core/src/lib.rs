// SPDX-License-Identifier: Apache-2.0
//! Bounded, allocation-free protobuf codecs for the `up-core` types.
//!
//! [`encode_status`] and [`decode_status`] convert [`up_core::UStatus`], and
//! [`encode_uuid`] and [`decode_uuid`] convert [`up_core::UUID`]:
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
//! consumed. They accept non-minimal varints, as the wire language does.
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
//! The Lean proofs cover every function that Charon extracts, on 32-bit and
//! 64-bit targets. Charon builds with `--cfg charon`, which leaves out the
//! trait impls that only callers use (`Debug`, `Display`, `Error`, `PartialEq`,
//! `Hash`, `From`, `Iterator`) and four thin functions that Aeneas cannot
//! translate: [`encode_status`], [`DecodedStatus::message`],
//! [`DecodedStatus::to_status`] and the detail iterator. Tests and Miri cover
//! those.
//!
//! PRODUCTION = NO-GO. SILICON_QUALIFICATION = NO-GO. ASIL-B = NO-GO.
//! Emulation evidence is QEMU_EMULATED_ONLY.
#![no_std]
#![forbid(unsafe_code)]
// `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

mod message;
pub mod skip;
mod status;
pub mod tag;
mod uuid;
pub mod varint;

pub use message::{DecodeError, EncodeError};
pub use skip::{skip_field, skip_group, GroupStackLimit, MAX_GROUP_DEPTH};
pub use status::{decode_status, DecodedStatus, StatusDetails};
#[cfg(not(charon))]
pub use status::{encode_status, encode_status as encode_status_into};
pub use tag::{is_valid_field_key, read_tag, WireTag, WireType, MAX_FIELD};
pub use uuid::{decode_uuid, encode_uuid, encode_uuid as encode_uuid_into, MAX_UUID_LEN};
pub use varint::{
    read_length_delimited, read_uint32, read_varint, read_varint_at_most_five_bytes, write_varint,
    VarintError,
};
