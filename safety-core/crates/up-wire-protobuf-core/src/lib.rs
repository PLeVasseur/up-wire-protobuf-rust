// SPDX-License-Identifier: Apache-2.0
//! Protobuf wire primitives for borrowed byte slices.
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
//! use up_wire_protobuf_core::{skip::skip_field, tag::read_tag};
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
//! The proof model derives only `Copy` and `Clone`, so every extracted
//! operation is covered by the refinement proofs. Ordinary builds also
//! derive `Debug`; Charon builds with `--cfg charon` and omits it. Callers
//! can match error variants and compare scalar projections directly.
//! The proofs cover 32-bit and 64-bit targets.
#![no_std]
#![forbid(unsafe_code)]

pub mod skip;
pub mod tag;
pub mod varint;
