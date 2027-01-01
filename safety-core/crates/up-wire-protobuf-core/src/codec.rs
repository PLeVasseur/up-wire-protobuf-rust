// SPDX-License-Identifier: Apache-2.0
//! [`up_core::WireCodec`] implementations for Protobuf wire framing.
//!
//! Registered under [`PROTOBUF_WIRE_FORMAT_ID`] (`WireFormatId(2)`, matching
//! `UPProtocol.Wires.Protobuf.encodingId`). [`ProtobufUuidCodec`],
//! [`ProtobufUUriCodec`], and [`ProtobufStatusCodec`] compose directly with
//! [`up_core::wire::encode_framed`] and [`up_core::wire::decode_framed`] over
//! [`up_core::NoEnvelope`] or an outer integrity envelope.

use crate::message::{bytes_eq, put_bytes};
use crate::status::{decode_status, encode_status};
use crate::uri::{decode_uuri, encode_uuri, UriDescriptor};
use crate::uuid::{decode_uprotocol_uuid, encode_uuid};
use up_core::frame::WireFormatId;
use up_core::status::{UStatus, UStatusCode};
use up_core::uri::UUri;
use up_core::uuid::UUID;
use up_core::wire::WireCodec;

/// Protobuf wire format identifier (`UPProtocol.Wires.Protobuf.encodingId = 2`).
pub const PROTOBUF_WIRE_FORMAT_ID: WireFormatId = WireFormatId(2);

/// [`WireCodec`] for uProtocol RFC 9562 UUIDv7 messages (`uuid.proto`).
///
/// Enforces [`UUID::is_uprotocol`] on both encoding and decoding so non-v7 and
/// [`UUID::NIL`] values are rejected fail-closed with
/// [`UStatusCode::INVALID_ARGUMENT`].
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed};
/// use up_core::{NoEnvelope, UUID};
/// use up_wire_protobuf_core::{ProtobufUuidCodec, MAX_UUID_LEN};
///
/// let id = UUID::from_words(0x0190_0000_0000_7000, 0x8000_0000_0000_0001);
/// let mut wire = [0u8; MAX_UUID_LEN];
/// let written = encode_framed(&ProtobufUuidCodec, &NoEnvelope, &id, &mut wire)?;
/// let mut decoded = UUID::NIL;
/// decode_framed(&ProtobufUuidCodec, &NoEnvelope, &wire[..written], &mut decoded)?;
/// assert_eq!(decoded, id);
/// # Ok::<(), up_core::UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtobufUuidCodec;

impl PartialEq for ProtobufUuidCodec {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for ProtobufUuidCodec {}

#[cfg(not(charon))]
impl core::hash::Hash for ProtobufUuidCodec {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, _state: &mut H) {}
}

impl WireCodec for ProtobufUuidCodec {
    type Message = UUID;

    fn wire_format(&self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }

    fn encode(&self, msg: &UUID, out: &mut [u8]) -> Result<usize, UStatusCode> {
        if !msg.is_uprotocol() {
            return Err(UStatusCode::INVALID_ARGUMENT);
        }
        match encode_uuid(msg, out) {
            Ok(written) => Ok(written),
            Err(error) => Err(error.to_status_code()),
        }
    }

    fn decode_into(&self, bytes: &[u8], out: &mut UUID) -> Result<(), UStatusCode> {
        match decode_uprotocol_uuid(bytes) {
            Ok(id) => {
                *out = id;
                Ok(())
            }
            Err(error) => Err(error.to_status_code()),
        }
    }
}

/// Bounded, caller-owned status message decoded or encoded in place without
/// heap allocation via [`ProtobufStatusCodec`].
///
/// Preserves the open signed [`UStatusCode`] and distinguishes an absent
/// developer message (`None`) from a present empty message (`Some("")`).
#[must_use]
#[derive(Copy, Clone)]
pub struct OwnedStatus<const MSG_CAP: usize> {
    code: UStatusCode,
    message_buf: [u8; MSG_CAP],
    message_len: usize,
    has_message: bool,
}

impl<const MSG_CAP: usize> OwnedStatus<MSG_CAP> {
    /// Empty `OK` status with no message, suitable for `.bss` or stack initialization.
    pub const EMPTY: Self = Self::from_code(UStatusCode::OK);

    /// Construct an owned status carrying `code` and no developer message.
    pub const fn from_code(code: UStatusCode) -> Self {
        Self {
            code,
            message_buf: [0u8; MSG_CAP],
            message_len: 0,
            has_message: false,
        }
    }

    /// Construct an owned status from `code` and an optional UTF-8 developer
    /// message fitting within `MSG_CAP` bytes.
    ///
    /// # Errors
    ///
    /// Returns [`UStatusCode::RESOURCE_EXHAUSTED`] if `text` exceeds
    /// `MSG_CAP` bytes.
    #[must_use = "handle a status message that exceeds MSG_CAP"]
    pub fn with_message(code: UStatusCode, text: Option<&str>) -> Result<Self, UStatusCode> {
        let mut owned = Self::from_code(code);
        if let Some(msg) = text {
            let bytes = msg.as_bytes();
            if bytes.len() > MSG_CAP {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            if put_bytes(&mut owned.message_buf, 0, bytes).is_none() {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            owned.message_len = bytes.len();
            owned.has_message = true;
        }
        Ok(owned)
    }

    /// The open signed status code.
    #[must_use = "the status code is the only result"]
    pub const fn code(&self) -> UStatusCode {
        self.code
    }

    /// The stored developer message as UTF-8 bytes, or `None` if absent.
    #[must_use]
    pub fn message_bytes(&self) -> Option<&[u8]> {
        if !self.has_message {
            return None;
        }
        self.message_buf.get(..self.message_len)
    }

    /// The stored developer message, or `None` if absent.
    #[must_use]
    pub fn message(&self) -> Option<&str> {
        match self.message_bytes() {
            Some(bytes) => match core::str::from_utf8(bytes) {
                Ok(text) => Some(text),
                Err(_) => None,
            },
            None => None,
        }
    }

    /// Borrow this owned status as a detail-free [`UStatus`].
    pub fn as_status(&self) -> UStatus<'_> {
        UStatus::with_details(self.code, self.message(), &[])
    }
}

impl<const MSG_CAP: usize> PartialEq for OwnedStatus<MSG_CAP> {
    fn eq(&self, other: &Self) -> bool {
        if self.code != other.code || self.has_message != other.has_message {
            return false;
        }
        match (self.message_bytes(), other.message_bytes()) {
            (None, None) => true,
            (Some(a), Some(b)) => bytes_eq(a, b),
            _ => false,
        }
    }
}

impl<const MSG_CAP: usize> Eq for OwnedStatus<MSG_CAP> {}

#[cfg(not(charon))]
impl<const MSG_CAP: usize> core::fmt::Debug for OwnedStatus<MSG_CAP> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OwnedStatus")
            .field("code", &self.code.raw_code())
            .field("message", &self.message())
            .finish()
    }
}

/// [`WireCodec`] for bounded, detail-free `UStatus` messages (`ustatus.proto`).
///
/// Decodes into caller-owned [`OwnedStatus<MSG_CAP>`] in place and fails closed
/// with [`UStatusCode::RESOURCE_EXHAUSTED`] (leaving `out` unchanged) if the
/// wire message exceeds `MSG_CAP` bytes or carries `Any` details. Use
/// [`decode_status`] and [`encode_status`] directly for zero-copy detail
/// payloads.
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed};
/// use up_core::{NoEnvelope, UStatusCode};
/// use up_wire_protobuf_core::{OwnedStatus, ProtobufStatusCodec};
///
/// let status = OwnedStatus::<32>::with_message(UStatusCode::NOT_FOUND, Some("gone"))?;
/// let mut wire = [0u8; 64];
/// let written = encode_framed(&ProtobufStatusCodec::<32>, &NoEnvelope, &status, &mut wire)?;
/// let mut decoded = OwnedStatus::<32>::EMPTY;
/// decode_framed(&ProtobufStatusCodec::<32>, &NoEnvelope, &wire[..written], &mut decoded)?;
/// assert_eq!(decoded, status);
/// # Ok::<(), UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtobufStatusCodec<const MSG_CAP: usize>;

impl<const MSG_CAP: usize> PartialEq for ProtobufStatusCodec<MSG_CAP> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<const MSG_CAP: usize> Eq for ProtobufStatusCodec<MSG_CAP> {}

#[cfg(not(charon))]
impl<const MSG_CAP: usize> core::hash::Hash for ProtobufStatusCodec<MSG_CAP> {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, _state: &mut H) {}
}

impl<const MSG_CAP: usize> WireCodec for ProtobufStatusCodec<MSG_CAP> {
    type Message = OwnedStatus<MSG_CAP>;

    fn wire_format(&self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }

    fn encode(&self, msg: &OwnedStatus<MSG_CAP>, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let borrowed = msg.as_status();
        match encode_status(&borrowed, out) {
            Ok(written) => Ok(written),
            Err(error) => Err(error.to_status_code()),
        }
    }

    fn decode_into(&self, bytes: &[u8], out: &mut OwnedStatus<MSG_CAP>) -> Result<(), UStatusCode> {
        let view = match decode_status(bytes) {
            Ok(view) => view,
            Err(error) => return Err(error.to_status_code()),
        };
        if view.detail_count() > 0 {
            return Err(UStatusCode::RESOURCE_EXHAUSTED);
        }
        if let Some(msg_bytes) = view.message_bytes() {
            if msg_bytes.len() > MSG_CAP {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            if put_bytes(&mut out.message_buf, 0, msg_bytes).is_none() {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            out.message_len = msg_bytes.len();
            out.has_message = true;
        } else {
            out.message_len = 0;
            out.has_message = false;
        }
        out.code = view.code();
        Ok(())
    }
}

/// [`WireCodec`] for protobuf `UUri` messages (`uri.proto`), bound to an
/// explicit [`UriDescriptor`].
///
/// Under [`UriDescriptor::Current`] ([`ProtobufUUriCodec::CURRENT`]), encodes
/// via [`encode_uuri`] and decodes via [`decode_uuri`], composing directly
/// with [`up_core::wire::encode_framed`] and [`up_core::wire::decode_framed`]
/// over [`up_core::NoEnvelope`] or an outer integrity envelope (such as
/// `up-wire-e2e`).
///
/// Under [`UriDescriptor::PackedAdapter`] ([`ProtobufUUriCodec::PACKED_ADAPTER`]),
/// decodes legacy `v1.6.0-alpha` Stage-5 packed-entity wire bytes into [`UUri`]
/// and fails closed on [`WireCodec::encode`] with [`UStatusCode::UNIMPLEMENTED`]
/// rather than silently emitting canonical bytes under a packed-adapter
/// configuration.
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed};
/// use up_core::{NoEnvelope, UUri};
/// use up_wire_protobuf_core::{ProtobufUUriCodec, MAX_UURI_LEN};
///
/// let uri = UUri::local(0x10A, 2, 1, 0x8001).expect("valid local UUri");
/// let mut wire = [0u8; MAX_UURI_LEN];
/// let written = encode_framed(&ProtobufUUriCodec::CURRENT, &NoEnvelope, &uri, &mut wire)?;
/// let mut decoded = UUri::any();
/// decode_framed(
///     &ProtobufUUriCodec::CURRENT,
///     &NoEnvelope,
///     &wire[..written],
///     &mut decoded,
/// )?;
/// assert_eq!(decoded, uri);
/// # Ok::<(), up_core::UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtobufUUriCodec {
    descriptor: UriDescriptor,
}

impl ProtobufUUriCodec {
    /// Canonical current-descriptor `UUri` codec (`UPProtocol.Wires.Protobuf.Descriptor.current`).
    pub const CURRENT: Self = Self::new(UriDescriptor::Current);

    /// Explicit `v1.6.0-alpha` Stage-5 packed-entity adapter codec
    /// (`UPProtocol.Wires.Protobuf.Descriptor.packedAdapter`).
    pub const PACKED_ADAPTER: Self = Self::new(UriDescriptor::PackedAdapter);

    /// Construct a `UUri` codec bound to an explicit [`UriDescriptor`].
    pub const fn new(descriptor: UriDescriptor) -> Self {
        Self { descriptor }
    }

    /// Return the explicit [`UriDescriptor`] configured for this codec.
    pub const fn descriptor(self) -> UriDescriptor {
        self.descriptor
    }
}

impl PartialEq for ProtobufUUriCodec {
    fn eq(&self, other: &Self) -> bool {
        self.descriptor == other.descriptor
    }
}

impl Eq for ProtobufUUriCodec {}

#[cfg(not(charon))]
impl core::hash::Hash for ProtobufUUriCodec {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.descriptor.hash(state);
    }
}

impl WireCodec for ProtobufUUriCodec {
    type Message = UUri;

    fn wire_format(&self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }

    fn encode(&self, msg: &UUri, out: &mut [u8]) -> Result<usize, UStatusCode> {
        match self.descriptor {
            UriDescriptor::Current => match encode_uuri(msg, out) {
                Ok(written) => Ok(written),
                Err(error) => Err(error.to_status_code()),
            },
            UriDescriptor::PackedAdapter => Err(UStatusCode::UNIMPLEMENTED),
        }
    }

    fn decode_into(&self, bytes: &[u8], out: &mut UUri) -> Result<(), UStatusCode> {
        match decode_uuri(self.descriptor, bytes) {
            Ok(decoded) => {
                *out = decoded;
                Ok(())
            }
            Err(error) => Err(error.to_status_code()),
        }
    }
}
