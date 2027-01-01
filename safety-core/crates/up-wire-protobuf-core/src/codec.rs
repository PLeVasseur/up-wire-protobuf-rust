// SPDX-License-Identifier: Apache-2.0
//! [`up_core::WireCodec`] implementations for Protobuf wire framing.
//!
//! Registered under [`PROTOBUF_WIRE_FORMAT_ID`] (`WireFormatId(2)`, matching
//! `UPProtocol.Wires.Protobuf.encodingId`). [`ProtobufUuidCodec`],
//! [`ProtobufUUriCodec`], [`ProtobufStatusCodec`], [`ProtobufAttributesCodec`],
//! and [`ProtobufMessageCodec`] compose directly with
//! [`up_core::wire::encode_framed`] and [`up_core::wire::decode_framed`] over
//! [`up_core::NoEnvelope`] or an outer integrity envelope.

use crate::attributes::{
    attributes_ref_eq, decode_uattributes_into, encode_uattributes, encode_umessage,
    finalize_into_owned_attributes, read_message_fields, resolve_span, AttrFields,
};
use crate::message::{bytes_eq, put_bytes};
use crate::status::{decode_status, encode_status, opt_bytes_eq};
use crate::uri::{decode_uuri, encode_uuri, UriDescriptor};
use crate::uuid::{decode_uprotocol_uuid, encode_uuid};
use up_core::attributes::{UAttributes, UAttributesRef, UMessage};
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

/// [`WireCodec`] for bounded protobuf `UAttributes` headers (`uattributes.proto`),
/// bound to an explicit [`UriDescriptor`] and inline `(TOKEN_CAP, TRACE_CAP)`
/// capacities.
///
/// Under [`UriDescriptor::Current`] ([`ProtobufAttributesCodec::CURRENT`]),
/// encodes [`UAttributes<TOKEN_CAP, TRACE_CAP>`] via [`encode_uattributes`] and
/// decodes in place via [`crate::decode_uattributes`] and
/// [`UAttributes::copy_from_raw_ref`], leaving `out` unchanged on every error
/// (including unknown `UMessageType` values or token/traceparent overflow).
///
/// Under [`UriDescriptor::PackedAdapter`] ([`ProtobufAttributesCodec::PACKED_ADAPTER`]),
/// decodes nested Stage-5 packed `UUri` `source`/`sink` fields and fails closed
/// on [`WireCodec::encode`] with [`UStatusCode::UNIMPLEMENTED`].
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed};
/// use up_core::{NoEnvelope, TopicAddress, UAttributes, UAttributesRef, UUri, UUID};
/// use up_wire_protobuf_core::ProtobufAttributesCodec;
///
/// let id = UUID::from_words(0x0190_0000_0000_7000, 0x8000_0000_0000_0001);
/// let topic = UUri::local(0x10AB, 1, 1, 0x8001).expect("valid topic");
/// let view = UAttributesRef::publish(id, TopicAddress::new(&topic).expect("topic"))
///     .expect("valid header");
/// let mut owned = UAttributes::<0, 0>::EMPTY;
/// owned.copy_from_raw_ref(&view).expect("fits");
/// let mut wire = [0u8; 64];
/// let codec = ProtobufAttributesCodec::<0, 0>::CURRENT;
/// let written = encode_framed(&codec, &NoEnvelope, &owned, &mut wire)?;
/// let mut decoded = UAttributes::<0, 0>::EMPTY;
/// decode_framed(&codec, &NoEnvelope, &wire[..written], &mut decoded)?;
/// assert_eq!(decoded, owned);
/// # Ok::<(), up_core::UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtobufAttributesCodec<const TOKEN_CAP: usize, const TRACE_CAP: usize> {
    descriptor: UriDescriptor,
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize> ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP> {
    /// Canonical current-descriptor `UAttributes` codec.
    pub const CURRENT: Self = Self::new(UriDescriptor::Current);

    /// Explicit `v1.6.0-alpha` Stage-5 packed-entity adapter `UAttributes` codec.
    pub const PACKED_ADAPTER: Self = Self::new(UriDescriptor::PackedAdapter);

    /// Construct a `UAttributes` codec bound to an explicit [`UriDescriptor`].
    pub const fn new(descriptor: UriDescriptor) -> Self {
        Self { descriptor }
    }

    /// Return the explicit [`UriDescriptor`] configured for this codec.
    pub const fn descriptor(self) -> UriDescriptor {
        self.descriptor
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize> PartialEq
    for ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP>
{
    fn eq(&self, other: &Self) -> bool {
        self.descriptor == other.descriptor
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize> Eq
    for ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP>
{
}

#[cfg(not(charon))]
impl<const TOKEN_CAP: usize, const TRACE_CAP: usize> core::hash::Hash
    for ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP>
{
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.descriptor.hash(state);
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize> WireCodec
    for ProtobufAttributesCodec<TOKEN_CAP, TRACE_CAP>
{
    type Message = UAttributes<TOKEN_CAP, TRACE_CAP>;

    fn wire_format(&self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }

    fn encode(
        &self,
        msg: &UAttributes<TOKEN_CAP, TRACE_CAP>,
        out: &mut [u8],
    ) -> Result<usize, UStatusCode> {
        match self.descriptor {
            UriDescriptor::Current => {
                let view = msg.as_attributes_ref();
                match encode_uattributes(&view, out) {
                    Ok(written) => Ok(written),
                    Err(error) => Err(error.to_status_code()),
                }
            }
            UriDescriptor::PackedAdapter => Err(UStatusCode::UNIMPLEMENTED),
        }
    }

    fn decode_into(
        &self,
        bytes: &[u8],
        out: &mut UAttributes<TOKEN_CAP, TRACE_CAP>,
    ) -> Result<(), UStatusCode> {
        decode_uattributes_into(self.descriptor, bytes, out)
    }
}

/// Bounded, caller-owned uProtocol message decoded or encoded in place without
/// heap allocation via [`ProtobufMessageCodec`].
///
/// Combines an owned [`UAttributes<TOKEN_CAP, TRACE_CAP>`] header with an
/// inline payload buffer of at most `PAYLOAD_CAP` bytes, preserving the
/// distinction between an absent payload (`None`) and a present empty payload
/// (`Some(&[])`).
///
/// [`Self::EMPTY`] is all-zero (`.bss`-placeable, `0 B .data`). Because
/// [`UAttributes`] holds credentials and is move-only, `OwnedMessage` is also
/// move-only, and its `Debug` impl delegates to [`UAttributes`] (never printing
/// token bytes or length).
#[must_use]
pub struct OwnedMessage<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> {
    attributes: UAttributes<TOKEN_CAP, TRACE_CAP>,
    payload_buf: [u8; PAYLOAD_CAP],
    payload_len: usize,
    has_payload: bool,
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize>
    OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    /// All-zero empty message with default attributes and no payload, suitable
    /// for `.bss` static placement or in-place initialization.
    pub const EMPTY: Self = Self::empty();

    /// Construct an empty message with default attributes and no payload.
    pub const fn empty() -> Self {
        Self {
            attributes: UAttributes::EMPTY,
            payload_buf: [0u8; PAYLOAD_CAP],
            payload_len: 0,
            has_payload: false,
        }
    }

    /// Borrow the owned [`UAttributes`] header.
    #[must_use]
    pub const fn attributes(&self) -> &UAttributes<TOKEN_CAP, TRACE_CAP> {
        &self.attributes
    }

    /// Borrow the stored payload bytes, or `None` when absent.
    #[must_use]
    pub fn payload(&self) -> Option<&[u8]> {
        if !self.has_payload {
            return None;
        }
        self.payload_buf.get(..self.payload_len)
    }

    /// Borrow this owned message as an [`up_core::UMessage`].
    pub fn as_umessage(&self) -> UMessage<'_> {
        UMessage {
            attributes: Some(self.attributes.as_attributes_ref()),
            payload: self.payload(),
        }
    }

    /// Overwrite this message in place from a borrowed [`UMessage`], checking
    /// `PAYLOAD_CAP`, `TOKEN_CAP`, and `TRACE_CAP` before mutating any field.
    ///
    /// When `msg.attributes` is `None`, the header is reset to default empty
    /// attributes matching `UPProtocol.Wires.Protobuf.WireMessage`.
    ///
    /// # Errors
    ///
    /// Returns [`UStatusCode::RESOURCE_EXHAUSTED`] if the payload, token, or
    /// traceparent exceeds this message's capacity. `self` is unchanged on
    /// refusal.
    #[must_use = "handle a message whose header or payload exceeds capacity"]
    pub fn copy_from_umessage(&mut self, msg: &UMessage<'_>) -> Result<(), UStatusCode> {
        let payload = msg.payload;
        if let Some(bytes) = payload {
            if bytes.len() > PAYLOAD_CAP {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
        }
        let empty = UAttributesRef::empty();
        let attrs_ref = match &msg.attributes {
            Some(header) => header,
            None => &empty,
        };
        if let Err(error) = self.attributes.copy_from_raw_ref(attrs_ref) {
            return Err(error.to_status_code());
        }
        if let Some(bytes) = payload {
            if put_bytes(&mut self.payload_buf, 0, bytes).is_none() {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            self.payload_len = bytes.len();
            self.has_payload = true;
        } else {
            self.payload_len = 0;
            self.has_payload = false;
        }
        Ok(())
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> PartialEq
    for OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    fn eq(&self, other: &Self) -> bool {
        attributes_ref_eq(
            &self.attributes.as_attributes_ref(),
            &other.attributes.as_attributes_ref(),
        ) && opt_bytes_eq(self.payload(), other.payload())
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> Eq
    for OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
}

#[cfg(not(charon))]
impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> core::fmt::Debug
    for OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OwnedMessage")
            .field("attributes", &self.attributes)
            .field("payload_len", &self.payload().map(<[u8]>::len))
            .finish()
    }
}

/// [`WireCodec`] for bounded full protobuf `UMessage` frames (`umessage.proto`),
/// composing directly with [`up_core::wire::encode_framed`] and
/// [`up_core::wire::decode_framed`] over [`up_core::NoEnvelope`] or outer
/// integrity envelopes (such as `up-wire-e2e`).
///
/// Under [`UriDescriptor::Current`] ([`ProtobufMessageCodec::CURRENT`]),
/// encodes [`OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>`] via
/// [`encode_umessage`] and decodes in place via [`crate::decode_umessage`] and
/// [`OwnedMessage::copy_from_umessage`], leaving `out` unchanged on every error.
///
/// Under [`UriDescriptor::PackedAdapter`] ([`ProtobufMessageCodec::PACKED_ADAPTER`]),
/// decodes nested Stage-5 packed `UUri` `source`/`sink` fields and fails closed
/// on [`WireCodec::encode`] with [`UStatusCode::UNIMPLEMENTED`].
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed};
/// use up_core::{EncodingId, NoEnvelope, TopicAddress, UMessage, UUri, UUID};
/// use up_wire_protobuf_core::{OwnedMessage, ProtobufMessageCodec};
///
/// let id = UUID::from_words(0x0190_0000_0000_7000, 0x8000_0000_0000_0001);
/// let topic = UUri::local(0x10AB, 1, 1, 0x8001).expect("valid topic");
/// let borrowed = UMessage::publish(id, TopicAddress::new(&topic).expect("topic"))
///     .expect("valid message")
///     .with_payload(EncodingId(2), b"hello");
/// let mut owned = OwnedMessage::<0, 0, 16>::EMPTY;
/// owned.copy_from_umessage(&borrowed)?;
/// let codec = ProtobufMessageCodec::<0, 0, 16>::CURRENT;
/// let mut wire = [0u8; 96];
/// let written = encode_framed(&codec, &NoEnvelope, &owned, &mut wire)?;
/// let mut decoded = OwnedMessage::<0, 0, 16>::EMPTY;
/// decode_framed(&codec, &NoEnvelope, &wire[..written], &mut decoded)?;
/// assert_eq!(decoded, owned);
/// # Ok::<(), up_core::UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtobufMessageCodec<
    const TOKEN_CAP: usize,
    const TRACE_CAP: usize,
    const PAYLOAD_CAP: usize,
> {
    descriptor: UriDescriptor,
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize>
    ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    /// Canonical current-descriptor `UMessage` codec.
    pub const CURRENT: Self = Self::new(UriDescriptor::Current);

    /// Explicit `v1.6.0-alpha` Stage-5 packed-entity adapter `UMessage` codec.
    pub const PACKED_ADAPTER: Self = Self::new(UriDescriptor::PackedAdapter);

    /// Construct a `UMessage` codec bound to an explicit [`UriDescriptor`].
    pub const fn new(descriptor: UriDescriptor) -> Self {
        Self { descriptor }
    }

    /// Return the explicit [`UriDescriptor`] configured for this codec.
    pub const fn descriptor(self) -> UriDescriptor {
        self.descriptor
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> PartialEq
    for ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    fn eq(&self, other: &Self) -> bool {
        self.descriptor == other.descriptor
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> Eq
    for ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
}

#[cfg(not(charon))]
impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> core::hash::Hash
    for ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.descriptor.hash(state);
    }
}

impl<const TOKEN_CAP: usize, const TRACE_CAP: usize, const PAYLOAD_CAP: usize> WireCodec
    for ProtobufMessageCodec<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>
{
    type Message = OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>;

    fn wire_format(&self) -> WireFormatId {
        PROTOBUF_WIRE_FORMAT_ID
    }

    fn encode(
        &self,
        msg: &OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>,
        out: &mut [u8],
    ) -> Result<usize, UStatusCode> {
        match self.descriptor {
            UriDescriptor::Current => {
                let borrowed = msg.as_umessage();
                match encode_umessage(&borrowed, out) {
                    Ok(written) => Ok(written),
                    Err(error) => Err(error.to_status_code()),
                }
            }
            UriDescriptor::PackedAdapter => Err(UStatusCode::UNIMPLEMENTED),
        }
    }

    fn decode_into(
        &self,
        bytes: &[u8],
        out: &mut OwnedMessage<TOKEN_CAP, TRACE_CAP, PAYLOAD_CAP>,
    ) -> Result<(), UStatusCode> {
        let mut acc = AttrFields::EMPTY;
        let payload_span = match read_message_fields(self.descriptor, &mut acc, bytes) {
            Ok(span) => span,
            Err(error) => return Err(error.to_status_code()),
        };
        let payload = match resolve_span(bytes, payload_span) {
            Ok(slice) => slice,
            Err(error) => return Err(error.to_status_code()),
        };
        if let Some(p) = payload {
            if p.len() > PAYLOAD_CAP {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
        }
        if let Err(error) =
            finalize_into_owned_attributes(self.descriptor, bytes, &acc, &mut out.attributes)
        {
            return Err(error);
        }
        if let Some(p) = payload {
            if put_bytes(&mut out.payload_buf, 0, p).is_none() {
                return Err(UStatusCode::RESOURCE_EXHAUSTED);
            }
            out.payload_len = p.len();
            out.has_payload = true;
        } else {
            out.payload_len = 0;
            out.has_payload = false;
        }
        Ok(())
    }
}
