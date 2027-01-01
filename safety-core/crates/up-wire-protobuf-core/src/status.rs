// SPDX-License-Identifier: Apache-2.0
//! Protobuf codec for [`up_core::UStatus`] (`ustatus.proto`).
//!
//! Decoding (`UPProtocol.Wires.Protobuf.status?`) validates the whole message
//! once and returns a [`DecodedStatus`] bound to the input. Encoding
//! (`UPProtocol.Wires.Protobuf.writeStatus?`) measures with [`head_len`] and
//! [`measure_details`], refuses, and only then writes with [`write_head`] and
//! [`write_details`]. Every function and trait implementation below (except
//! `core::fmt::Debug`) is extracted directly into Charon/Aeneas.

use crate::message::{
    block_len, byte_span, bytes_eq, is_valid_utf8_range, put_block, put_byte, put_varint,
    read_block, skip_unknown, DecodeError, EncodeError,
};
use crate::tag::read_tag;
use crate::varint::{read_varint, write_varint};
use up_core::status::{UStatus, UStatusCode};

/// The fields seen so far, with the message as a range of the input. Private:
/// a range is meaningless without the input that [`DecodedStatus`] holds.
#[derive(Copy, Clone)]
struct StatusFields {
    code_value: i32,
    message_span: Option<(usize, usize)>,
    detail_total: usize,
}

/// Parametric detail producer keeping nested borrows out of the `fill_slots`
/// loop state in Aeneas.
trait DetailSource<T> {
    fn next_at(&self, offset: usize) -> Option<(T, usize)>;
}

impl<'a> DetailSource<&'a [u8]> for &'a [u8] {
    fn next_at(&self, offset: usize) -> Option<(&'a [u8], usize)> {
        next_detail(self, offset)
    }
}

/// Fill the first `count` slots from `source` in one pass.
fn fill_slots<T: Copy, S: DetailSource<T>>(source: &S, slots: &mut [T], count: usize) -> bool {
    let mut index: usize = 0;
    let mut offset: usize = 0;
    while index < count {
        let Some((item, stop)) = source.next_at(offset) else {
            return false;
        };
        let Some(slot) = slots.get_mut(index) else {
            return false;
        };
        *slot = item;
        offset = stop;
        // Cannot wrap: `index < count`.
        index = index.wrapping_add(1);
    }
    true
}

/// A validated `UStatus` message that borrows the bytes it was decoded from.
///
/// Only [`decode_status`] creates one, and it validates the whole input first.
/// The accessors cannot fail and never ask for the input again. Text and
/// details borrow the input, not the view.
///
/// Two views are equal when their codes, messages and details are equal, even
/// if the encodings differ. `Debug` prints the number of details, not their
/// bytes.
///
/// ```
/// use up_core::UCode;
/// use up_wire_protobuf_core::{decode_status, DecodeError};
///
/// let view = decode_status(b"\x08\x05\x12\x04gone\x1a\x03\x0a\x01x")?;
/// assert_eq!(view.code().canonical_code(), Some(UCode::NotFound));
/// assert_eq!(view.message(), Some("gone"));
/// assert_eq!(view.detail_count(), 1);
/// assert!(view.details().eq([b"\x0a\x01x"]));
/// # Ok::<(), DecodeError>(())
/// ```
///
/// A view cannot be forged:
///
/// ```compile_fail,E0451
/// use up_wire_protobuf_core::{decode_status, DecodedStatus};
/// let view = decode_status(&[]).unwrap();
/// let forged = DecodedStatus { input: &[0xff], ..view };
/// ```
///
/// It cannot outlive its input:
///
/// ```compile_fail,E0597
/// use up_wire_protobuf_core::decode_status;
/// let view = {
///     let input = [0x08, 0x05];
///     decode_status(&input)
/// };
/// assert!(view.is_ok());
/// ```
///
/// The input cannot change while text or details borrowed from it are in use:
///
/// ```compile_fail,E0506
/// use up_wire_protobuf_core::decode_status;
/// let mut input = [0x12, 0x01, b'm'];
/// let text = decode_status(&input).unwrap().message();
/// input[2] = 0xff;
/// assert_eq!(text, Some("m"));
/// ```
#[must_use]
#[derive(Copy, Clone)]
pub struct DecodedStatus<'a> {
    input: &'a [u8],
    fields: StatusFields,
}

impl<'a> DecodedStatus<'a> {
    /// The open status code, including negative and unrecognized numbers.
    #[must_use = "the code is the only result"]
    pub const fn code(&self) -> UStatusCode {
        UStatusCode::from_raw(self.fields.code_value)
    }

    /// The developer message as validated UTF-8 bytes, in constant time.
    ///
    /// Same presence rules as [`message`](Self::message). Use this accessor
    /// for the original bytes. The text accessor also runs the standard
    /// library's safe UTF-8 check.
    #[must_use]
    pub fn message_bytes(&self) -> Option<&'a [u8]> {
        match self.fields.message_span {
            Some((first, stop)) => byte_span(self.input, first, stop),
            None => None,
        }
    }

    /// The developer message. `None` means absent and `Some("")` means present
    /// but empty.
    ///
    /// Takes time linear in the message length. See
    /// [`message_bytes`](Self::message_bytes) for the raw bytes.
    #[must_use]
    pub fn message(&self) -> Option<&'a str> {
        match self.message_bytes() {
            // Always `Ok`: `decode_status` accepts strict UTF-8 only, and the
            // proofs show these bytes are the specification's string.
            Some(utf8) => match core::str::from_utf8(utf8) {
                Ok(text) => Some(text),
                Err(_) => None,
            },
            None => None,
        }
    }

    /// The number of details.
    #[must_use]
    pub const fn detail_count(&self) -> usize {
        self.fields.detail_total
    }

    /// The details in message order, each a serialized `google.protobuf.Any`.
    ///
    /// Iterating over all of them reads the input once.
    pub const fn details(&self) -> StatusDetails<'a> {
        StatusDetails {
            input: self.input,
            offset: 0,
            remaining: self.fields.detail_total,
        }
    }

    /// The decoded value as a [`UStatus`], with the details collected into the
    /// front of `slots`.
    ///
    /// Returns `None`, leaving `slots` unchanged, if there are fewer slots than
    /// [`detail_count`](Self::detail_count).
    ///
    /// ```
    /// use up_core::{UCode, UStatus};
    /// use up_wire_protobuf_core::{decode_status, DecodeError};
    ///
    /// let view = decode_status(b"\x08\x05\x1a\x03\x0a\x01x")?;
    /// let mut slots = [&[][..]; 4];
    /// let details: &[&[u8]] = &[b"\x0a\x01x"];
    /// let expected = UStatus::with_details(UCode::NotFound.into(), None, details);
    /// assert_eq!(view.to_status(&mut slots), Some(expected));
    /// assert_eq!(view.to_status(&mut []), None);
    /// # Ok::<(), DecodeError>(())
    /// ```
    #[must_use]
    pub fn to_status<'s>(self, slots: &'s mut [&'a [u8]]) -> Option<UStatus<'s>> {
        let count = self.detail_count();
        let Some(filled) = slots.get_mut(..count) else {
            return None;
        };
        let input = self.input;
        if !fill_slots(&input, filled, count) {
            return None;
        }
        Some(UStatus::with_details(self.code(), self.message(), filled))
    }
}

/// Byte-wise equality of two optional slices.
pub(crate) fn opt_bytes_eq(left: Option<&[u8]>, right: Option<&[u8]>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => bytes_eq(a, b),
        _ => false,
    }
}

/// Compare two validated status inputs' first `count` details in message order.
fn details_iter_eq(left: &[u8], right: &[u8], count: usize) -> bool {
    let mut remaining = count;
    let mut left_offset: usize = 0;
    let mut right_offset: usize = 0;
    let mut equal = true;
    while remaining > 0 && equal {
        match (
            next_detail(left, left_offset),
            next_detail(right, right_offset),
        ) {
            (Some((a, next_left)), Some((b, next_right))) => {
                if bytes_eq(a, b) {
                    left_offset = next_left;
                    right_offset = next_right;
                    // Cannot wrap: `remaining > 0`.
                    remaining = remaining.wrapping_sub(1);
                } else {
                    equal = false;
                }
            }
            _ => {
                equal = false;
            }
        }
    }
    equal
}

impl PartialEq for DecodedStatus<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.code() == other.code()
            && self.detail_count() == other.detail_count()
            && opt_bytes_eq(self.message_bytes(), other.message_bytes())
            && details_iter_eq(self.input, other.input, self.detail_count())
    }
}

impl Eq for DecodedStatus<'_> {}

#[cfg(not(charon))]
impl core::fmt::Debug for DecodedStatus<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DecodedStatus")
            .field("code", &self.code().raw_code())
            .field("message", &self.message())
            .field("detail_count", &self.detail_count())
            .finish()
    }
}

/// Iterator over the details of a [`DecodedStatus`], in message order.
///
/// Each item borrows the decoded input. Created by [`DecodedStatus::details`].
#[must_use = "iterators are lazy"]
#[derive(Clone)]
pub struct StatusDetails<'a> {
    input: &'a [u8],
    /// Where the next field key starts.
    offset: usize,
    /// The number of details at or after `offset`.
    remaining: usize,
}

impl<'a> StatusDetails<'a> {
    /// Advance the cursor by one detail, returning the next `Any` slice.
    #[must_use]
    pub fn next_item(&mut self) -> Option<&'a [u8]> {
        if self.remaining == 0 {
            return None;
        }
        let Some((detail, stop)) = next_detail(self.input, self.offset) else {
            return None;
        };
        self.offset = stop;
        // Cannot wrap: `remaining` is not zero.
        self.remaining = self.remaining.wrapping_sub(1);
        Some(detail)
    }

    /// Number of details still unread.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.remaining
    }

    /// Exact lower and upper remaining-item bounds for [`Iterator::size_hint`].
    #[must_use]
    pub const fn size_hint_bounds(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

#[cfg(not(charon))]
mod cold {
    use super::StatusDetails;

    // Aeneas's stdlib `Iterator` model omits `size_hint`; the logic itself
    // lives in `StatusDetails::next_item` and `StatusDetails::size_hint_bounds`
    // above, both of which are extracted and proved directly.
    impl<'a> Iterator for StatusDetails<'a> {
        type Item = &'a [u8];

        #[inline]
        fn next(&mut self) -> Option<Self::Item> {
            self.next_item()
        }

        #[inline]
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.size_hint_bounds()
        }
    }

    impl ExactSizeIterator for StatusDetails<'_> {}

    impl core::iter::FusedIterator for StatusDetails<'_> {}
}

#[cfg(not(charon))]
impl core::fmt::Debug for StatusDetails<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("StatusDetails")
            .field("remaining", &self.remaining)
            .finish()
    }
}

/// The range of the first detail body whose key is at or after `offset`, a
/// field boundary of a validated status message.
fn find_detail(bytes: &[u8], offset: usize) -> Option<(usize, usize)> {
    let mut cursor = offset;
    while let Some(rest) = bytes.get(cursor..) {
        // Also the end of the input: an empty slice holds no key.
        let Some((key, key_len)) = read_tag(rest) else {
            return None;
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = cursor.wrapping_add(key_len);
        if key.field_number() == 3 {
            let Ok(span) = read_block(key.wire_type(), bytes, start) else {
                return None;
            };
            return Some(span);
        }
        match skip_unknown(key.field_number(), key.wire_type(), bytes, start) {
            Ok(stop) => cursor = stop,
            Err(_) => return None,
        }
    }
    None
}

/// The next detail at or after the field boundary `offset`, and the field
/// boundary after it.
fn next_detail(bytes: &[u8], offset: usize) -> Option<(&[u8], usize)> {
    let Some((first, stop)) = find_detail(bytes, offset) else {
        return None;
    };
    let Some(detail) = byte_span(bytes, first, stop) else {
        return None;
    };
    Some((detail, stop))
}

/// Decode a protobuf `int32` varint value (`int32?`): below `2^31`, or the
/// ten-byte sign-extended form of a negative number.
fn signed_code(value: u64) -> Option<i32> {
    if value < 0x8000_0000 || value >= 0xFFFF_FFFF_8000_0000 {
        // The low 32 bits are the exact two's complement value in both ranges.
        let [b0, b1, b2, b3, ..] = value.to_le_bytes();
        Some(i32::from_le_bytes([b0, b1, b2, b3]))
    } else {
        None
    }
}

/// Sign-extend an `i32` to its 64-bit two's complement representation without
/// raw sign-changing casts.
pub(crate) const fn sign_extend_i32(raw: i32) -> u64 {
    let [b0, b1, b2, b3] = raw.to_le_bytes();
    let sign = if raw < 0 { 0xff } else { 0x00 };
    u64::from_le_bytes([b0, b1, b2, b3, sign, sign, sign, sign])
}

/// Process the `Any` field whose key ends at `start`. Returns the end offset.
fn read_any_field(
    field_number: u32,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<usize, DecodeError> {
    if field_number == 1 {
        let (first, stop) = match read_block(wire_type, bytes, start) {
            Ok(span) => span,
            Err(error) => return Err(error),
        };
        if is_valid_utf8_range(bytes, first, stop) {
            return Ok(stop);
        }
        return Err(DecodeError::Malformed);
    }
    if field_number == 2 {
        return match read_block(wire_type, bytes, start) {
            Ok((_, stop)) => Ok(stop),
            Err(error) => Err(error),
        };
    }
    skip_unknown(field_number, wire_type, bytes, start)
}

/// Validate one serialized `google.protobuf.Any` envelope (`anyValid`). The
/// type URL (field 1) must be UTF-8 and the value (field 2) length-delimited.
/// The contents stay opaque.
fn check_any(bytes: &[u8]) -> Result<(), DecodeError> {
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(());
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        match read_any_field(key.field_number(), key.wire_type(), bytes, start) {
            Ok(stop) => offset = stop,
            Err(error) => return Err(error),
        }
    }
    Err(DecodeError::Malformed)
}

/// Read the code whose body starts at `start`. Returns the code and the end
/// offset.
pub(crate) fn read_code(
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(i32, usize), DecodeError> {
    if wire_type != 0 {
        return Err(DecodeError::Malformed);
    }
    let Some(body) = bytes.get(start..) else {
        return Err(DecodeError::Malformed);
    };
    let Some((value, size)) = read_varint(body) else {
        return Err(DecodeError::Malformed);
    };
    let Some(code) = signed_code(value) else {
        return Err(DecodeError::OutOfRange);
    };
    // Cannot wrap: the varint lies within `bytes`.
    Ok((code, start.wrapping_add(size)))
}

/// Read the detail whose body starts at `start` and count it. Returns the
/// updated fields and the end offset.
fn read_detail(
    seen: StatusFields,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(StatusFields, usize), DecodeError> {
    let (first, stop) = match read_block(wire_type, bytes, start) {
        Ok(span) => span,
        Err(error) => return Err(error),
    };
    let Some(detail) = byte_span(bytes, first, stop) else {
        return Err(DecodeError::Malformed);
    };
    if let Err(error) = check_any(detail) {
        return Err(error);
    }
    let mut next = seen;
    // Cannot wrap: each detail occupies at least its key byte.
    next.detail_total = seen.detail_total.wrapping_add(1);
    Ok((next, stop))
}

/// Process the status field whose key ends at `start`. Returns the updated
/// fields and the end offset.
fn read_status_field(
    seen: StatusFields,
    field_number: u32,
    wire_type: u8,
    bytes: &[u8],
    start: usize,
) -> Result<(StatusFields, usize), DecodeError> {
    if field_number == 1 {
        let (code, stop) = match read_code(wire_type, bytes, start) {
            Ok(read) => read,
            Err(error) => return Err(error),
        };
        let mut next = seen;
        next.code_value = code;
        return Ok((next, stop));
    }
    if field_number == 2 {
        let (first, stop) = match read_block(wire_type, bytes, start) {
            Ok(span) => span,
            Err(error) => return Err(error),
        };
        if !is_valid_utf8_range(bytes, first, stop) {
            return Err(DecodeError::Malformed);
        }
        let mut next = seen;
        next.message_span = Some((first, stop));
        return Ok((next, stop));
    }
    if field_number == 3 {
        return read_detail(seen, wire_type, bytes, start);
    }
    match skip_unknown(field_number, wire_type, bytes, start) {
        Ok(stop) => Ok((seen, stop)),
        Err(error) => Err(error),
    }
}

/// Decode a protobuf `UStatus` message (`UPProtocol.Wires.Protobuf.status?`
/// under the GD-1 bound).
///
/// All of `bytes` is one message. It has a signed 32-bit code (field 1), an
/// optional UTF-8 message (field 2) and serialized `google.protobuf.Any`
/// details (field 3, repeated). Every part is validated before the view is
/// returned, including each detail envelope.
///
/// The code stays open: negative and unrecognized numbers are kept, and an
/// omitted code is zero (`UCode::Ok`). The last code and the last message win.
/// Well-formed unknown fields are skipped.
///
/// # Errors
///
/// Returns [`DecodeError::OutOfRange`] for a code outside `int32`,
/// [`DecodeError::GroupDepthExceeded`] at the first skipped unknown group
/// that would open a 65th nested group, including inside a detail, and
/// [`DecodeError::Malformed`] for every other input that
/// `UPProtocol.Wires.Protobuf.status?` also rejects.
///
/// ```
/// use up_core::UCode;
/// use up_wire_protobuf_core::{decode_status, DecodeError};
///
/// // Code -1 as the ten-byte sign-extended varint.
/// let minus_one = [0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
/// assert_eq!(decode_status(&minus_one)?.code().raw_code(), -1);
/// // An empty message is `UCode::Ok`.
/// assert_eq!(decode_status(&[])?.code().canonical_code(), Some(UCode::Ok));
/// // 2^31 is not an `int32`.
/// let too_big = [0x08, 0x80, 0x80, 0x80, 0x80, 0x08];
/// assert_eq!(decode_status(&too_big), Err(DecodeError::OutOfRange));
/// # Ok::<(), DecodeError>(())
/// ```
pub fn decode_status(bytes: &[u8]) -> Result<DecodedStatus<'_>, DecodeError> {
    match read_fields(bytes) {
        Ok(fields) => Ok(DecodedStatus {
            input: bytes,
            fields,
        }),
        Err(error) => Err(error),
    }
}

/// Validate the whole status message and collect its fields.
fn read_fields(bytes: &[u8]) -> Result<StatusFields, DecodeError> {
    let mut seen = StatusFields {
        code_value: 0,
        message_span: None,
        detail_total: 0,
    };
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        if rest.is_empty() {
            return Ok(seen);
        }
        let Some((key, key_len)) = read_tag(rest) else {
            return Err(DecodeError::Malformed);
        };
        // Cannot wrap: the key lies within `bytes`.
        let start = offset.wrapping_add(key_len);
        match read_status_field(seen, key.field_number(), key.wire_type(), bytes, start) {
            Ok((next, stop)) => {
                seen = next;
                offset = stop;
            }
            Err(error) => return Err(error),
        }
    }
    Err(DecodeError::Malformed)
}

/// The bytes [`write_head`] writes for the code and the UTF-8 message `text`.
fn head_len(code: UStatusCode, text: Option<&[u8]>) -> Result<usize, EncodeError> {
    let raw = code.raw_code();
    let mut length: usize = 0;
    if raw != 0 {
        // Sign-extend a negative code to the ten-byte form.
        let (_, size) = write_varint(sign_extend_i32(raw));
        // Cannot wrap: `size <= 10`.
        length = size.wrapping_add(1);
    }
    if let Some(utf8) = text {
        let Some(size) = block_len(utf8) else {
            return Err(EncodeError::MessageTooLong);
        };
        // Cannot wrap: `size < 2^31 + 12` and `length <= 11`.
        length = length.wrapping_add(size);
    }
    Ok(length)
}

/// Validate the detail at position `index` and add the bytes [`write_detail`]
/// writes for it to `total`.
fn detail_len(detail: &[u8], index: usize, total: usize) -> Result<usize, EncodeError> {
    let Some(size) = block_len(detail) else {
        return Err(EncodeError::DetailTooLong { index });
    };
    if let Err(reason) = check_any(detail) {
        return Err(EncodeError::InvalidDetail { index, reason });
    }
    match total.checked_add(size) {
        Some(sum) => Ok(sum),
        // No buffer holds more than `usize::MAX` bytes.
        None => Err(EncodeError::OutputTooSmall),
    }
}

/// Write the code and message fields at the start of `out`. Returns the offset
/// after them, or `None` when they do not fit.
fn write_head(code: UStatusCode, text: Option<&[u8]>, out: &mut [u8]) -> Option<usize> {
    let raw = code.raw_code();
    let mut offset: usize = 0;
    if raw != 0 {
        let Some(next) = put_byte(out, offset, 0x08) else {
            return None;
        };
        // Sign-extend a negative code to the ten-byte form.
        let Some(stop) = put_varint(out, next, sign_extend_i32(raw)) else {
            return None;
        };
        offset = stop;
    }
    if let Some(utf8) = text {
        let Some(stop) = put_block(out, offset, 0x12, utf8) else {
            return None;
        };
        offset = stop;
    }
    Some(offset)
}

/// Write `detail` as a detail field at `offset`. Returns the offset after it,
/// or `None` when it does not fit.
fn write_detail(detail: &[u8], out: &mut [u8], offset: usize) -> Option<usize> {
    put_block(out, offset, 0x1A, detail)
}

/// Static dispatch keeps nested borrows out of the loop's scalar state in
/// Aeneas when traversing `&[&[u8]]` detail slices.
trait DetailSlice {
    fn detail_len_at(&self, index: usize, total: usize) -> Result<usize, EncodeError>;
    fn write_detail_at(&self, index: usize, out: &mut [u8], offset: usize) -> Option<usize>;
}

impl DetailSlice for &[&[u8]] {
    fn detail_len_at(&self, index: usize, total: usize) -> Result<usize, EncodeError> {
        match self.get(index) {
            Some(&detail) => detail_len(detail, index, total),
            None => Ok(total),
        }
    }

    fn write_detail_at(&self, index: usize, out: &mut [u8], offset: usize) -> Option<usize> {
        match self.get(index) {
            Some(&detail) => write_detail(detail, out, offset),
            None => Some(offset),
        }
    }
}

/// Validate and sum the encoded byte length of the first `count` details.
fn measure_details<T: DetailSlice>(
    details: &T,
    count: usize,
    initial_total: usize,
) -> Result<usize, EncodeError> {
    let mut total = initial_total;
    let mut index: usize = 0;
    while index < count {
        total = match details.detail_len_at(index, total) {
            Ok(next) => next,
            Err(error) => return Err(error),
        };
        // Cannot wrap: `index < count`.
        index = index.wrapping_add(1);
    }
    Ok(total)
}

/// Write the first `count` details starting at `initial_offset`.
fn write_details<T: DetailSlice>(
    details: &T,
    count: usize,
    out: &mut [u8],
    initial_offset: usize,
) -> Option<usize> {
    let mut offset = initial_offset;
    let mut index: usize = 0;
    while index < count {
        let Some(next) = details.write_detail_at(index, out, offset) else {
            return None;
        };
        offset = next;
        // Cannot wrap: `index < count`.
        index = index.wrapping_add(1);
    }
    Some(offset)
}

/// Encode `status` as a protobuf `UStatus` message
/// (`UPProtocol.Wires.Protobuf.writeStatus?`) at the start of `out`. Returns
/// the number of bytes written.
///
/// A zero code is omitted, a negative code uses the ten-byte sign-extended
/// varint and a present empty message is kept. Bytes of `out` past the
/// returned length are left alone.
///
/// # Errors
///
/// The first problem found, in this order. `out` is unchanged on every error.
///
/// 1. [`EncodeError::MessageTooLong`].
/// 2. For each detail in turn, [`EncodeError::DetailTooLong`] or
///    [`EncodeError::InvalidDetail`].
/// 3. [`EncodeError::OutputTooSmall`]. This comes earlier only if the total
///    length overflows `usize`.
///
/// ```
/// use up_core::{UCode, UStatus};
/// use up_wire_protobuf_core::{encode_status, DecodeError, EncodeError};
///
/// let details: &[&[u8]] = &[b"\x0a\x01x"]; // an `Any` with type URL "x"
/// let status = UStatus::with_details(UCode::NotFound.into(), Some("gone"), details);
/// let mut out = [0; 32];
/// let length = encode_status(&status, &mut out)?;
/// assert_eq!(&out[..length], b"\x08\x05\x12\x04gone\x1a\x03\x0a\x01x");
///
/// let details: &[&[u8]] = &[b"\x0a\x01x", b"\x0a\x05"]; // the second is truncated
/// let status = UStatus::with_details(UCode::NotFound.into(), None, details);
/// let refused = EncodeError::InvalidDetail { index: 1, reason: DecodeError::Malformed };
/// assert_eq!(encode_status(&status, &mut out), Err(refused));
/// # Ok::<(), EncodeError>(())
/// ```
pub fn encode_status(value: &UStatus<'_>, out: &mut [u8]) -> Result<usize, EncodeError> {
    let code = value.code();
    let text = match value.message() {
        Some(s) => Some(s.as_bytes()),
        None => None,
    };
    let head = match head_len(code, text) {
        Ok(len) => len,
        Err(error) => return Err(error),
    };
    let details = value.details();
    let count = details.len();
    let total = match measure_details(&details, count, head) {
        Ok(len) => len,
        Err(error) => return Err(error),
    };
    // Last refusal. The steps below write exactly `total` bytes, so they cannot
    // fail and an `Err` never follows a write.
    if total > out.len() {
        return Err(EncodeError::OutputTooSmall);
    }
    let Some(offset) = write_head(code, text, out) else {
        return Err(EncodeError::OutputTooSmall);
    };
    match write_details(&details, count, out, offset) {
        Some(written) => Ok(written),
        None => Err(EncodeError::OutputTooSmall),
    }
}
