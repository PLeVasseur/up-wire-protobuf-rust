// SPDX-License-Identifier: Apache-2.0
//! Unknown fields and well-nested groups.
//!
//! Callers supply the already-read field number and a slice starting at
//! its body. The group scanner uses a fixed array of field numbers and
//! always consumes at least one key before continuing. The array needs
//! 256 bytes irrespective of message size or actual nesting.
//!
//! GD-1 limits simultaneous open groups to 64. The frozen protobuf
//! decoder uses input length as fuel and has no separate depth limit.
//! Beyond this profile the scanner stops immediately at the first
//! excess opening key, even when the closing suffix is missing.

use crate::tag::read_tag;
use crate::varint::{read_length_delimited, read_varint};

/// Failure while scanning a field with the bounded group stack.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum GroupStackLimit {
    /// Invalid key, body, or closing group.
    Malformed,
    /// A valid start key would open the 65th group (GD-1).
    GroupDepthExceeded,
}

#[cfg(not(charon))]
impl core::fmt::Display for GroupStackLimit {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Malformed => "skipped field has an invalid key, body or closing group",
            Self::GroupDepthExceeded => "skipped field nests more than 64 open groups",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for GroupStackLimit {}

/// `GD-1`: the largest number of simultaneously open unknown groups.
pub const MAX_GROUP_DEPTH: usize = 64;

/// Replace `slots[index]` by `value` in place; no change when `index` is out of range.
fn store_field<const N: usize>(slots: &mut [u32; N], index: usize, value: u32) {
    if let Some(slot) = slots.get_mut(index) {
        *slot = value;
    }
}

/// Bytes taken by a fixed-width body: eight for `wire_type == 1`, four for
/// `wire_type == 5`. `None` for any other code or a body that is too short.
///
/// `skip_fixed` and [`skip_value`] are separate, never-inlined functions so
/// that no function compares the wire code against four or more constants.
/// LLVM would lower such a comparison chain to a jump table, and the
/// resulting indirect branch would leave the static stack bound unknown.
#[inline(never)]
fn skip_fixed(wire_type: u8, body: &[u8]) -> Option<usize> {
    let width: usize = if wire_type == 1 {
        8
    } else if wire_type == 5 {
        4
    } else {
        return None;
    };
    if body.len() >= width {
        Some(width)
    } else {
        None
    }
}

/// Bytes taken by a body that is not a group delimiter (`skipFieldValue`
/// for wire codes 0, 1, 2 and 5). `None` for codes 3, 4, 6 and 7 and for
/// a malformed or incomplete body.
#[inline(never)]
fn skip_value(wire_type: u8, body: &[u8]) -> Option<usize> {
    if wire_type == 0 {
        let Some((_, size)) = read_varint(body) else {
            return None;
        };
        Some(size)
    } else if wire_type == 2 {
        let Some((header, length)) = read_length_delimited(body) else {
            return None;
        };
        // Cannot wrap: both lie within `body`.
        Some(header.wrapping_add(length))
    } else {
        skip_fixed(wire_type, body)
    }
}

/// Skip one field body of the given wire type (`skipFieldValue`, with the
/// `GD-1` group bound). For a start-group (`wire_type == 3`), `field_number` is the
/// group's field number. Returns the bytes consumed.
///
/// # Errors
///
/// Reserved codes, a standalone closing key and incomplete bodies are
/// [`GroupStackLimit::Malformed`]. Groups also propagate the distinct
/// depth error from [`skip_group`].
///
/// ```
/// use up_wire_protobuf_core::skip::{skip_field, GroupStackLimit};
///
/// assert!(matches!(skip_field(1, 0, &[0x96, 0x01, 0x08]), Ok(2)));
/// assert!(matches!(skip_field(1, 5, &[1, 2, 3, 4, 5]), Ok(4)));
/// // A standalone end-group key and a reserved code are malformed.
/// assert!(matches!(skip_field(1, 4, &[]), Err(GroupStackLimit::Malformed)));
/// assert!(matches!(skip_field(1, 6, &[0]), Err(GroupStackLimit::Malformed)));
/// ```
#[must_use = "check for malformed input and excessive nesting"]
pub fn skip_field(
    field_number: u32,
    wire_type: u8,
    bytes: &[u8],
) -> Result<usize, GroupStackLimit> {
    if wire_type == 3 {
        skip_group(field_number, bytes)
    } else if let Some(size) = skip_value(wire_type, bytes) {
        Ok(size)
    } else {
        Err(GroupStackLimit::Malformed)
    }
}

/// Skip the body of an unknown group whose start-group key named `field_number`,
/// through its matching end-group key (`skipGroups`, with the `GD-1` bound).
/// Nested groups must close in order with matching field numbers, and at most
/// [`MAX_GROUP_DEPTH`] groups may be open at once. Returns the bytes consumed,
/// including the closing key.
///
/// The first matching outer close ends the scan. The suffix is left for
/// the enclosing decoder. An end key for any other field is malformed,
/// even if a matching group occurs lower in the stack.
///
/// # Errors
///
/// Returns [`GroupStackLimit::GroupDepthExceeded`] at the first attempted
/// push beyond depth 64. All other wire failures are
/// [`GroupStackLimit::Malformed`].
///
/// ```
/// use up_wire_protobuf_core::skip::{skip_group, GroupStackLimit, MAX_GROUP_DEPTH};
///
/// // Group 1 holds field 2 (varint 5) and closes with the end key `0x0c`.
/// assert!(matches!(skip_group(1, &[0x10, 0x05, 0x0c, 0xff]), Ok(3)));
/// // Closing with the wrong field number is malformed.
/// assert!(matches!(skip_group(1, &[0x14]), Err(GroupStackLimit::Malformed)));
/// // 64 groups may be open at once; the 65th start key is refused.
/// let nested = [0x0b_u8; MAX_GROUP_DEPTH];
/// assert!(matches!(skip_group(1, &nested), Err(GroupStackLimit::GroupDepthExceeded)));
/// ```
#[must_use = "check for malformed input and excessive nesting"]
pub fn skip_group(field_number: u32, bytes: &[u8]) -> Result<usize, GroupStackLimit> {
    // Field numbers of the open groups; `stack[depth - 1]` is the innermost.
    // Only `stack[..depth]` is ever read, so every slot may start with the
    // outer field number. Filling with a run-time value keeps the 256-byte
    // array out of `memset`, and the in-place stores avoid `memcpy`.
    let mut stack = [field_number; MAX_GROUP_DEPTH];
    let mut depth: usize = 1;
    let mut offset: usize = 0;
    while let Some(rest) = bytes.get(offset..) {
        let Some((decoded_tag, key_len)) = read_tag(rest) else {
            return Err(GroupStackLimit::Malformed);
        };
        let Some(body) = rest.get(key_len..) else {
            return Err(GroupStackLimit::Malformed);
        };
        let wire_type = decoded_tag.wire_type();
        let skipped = if wire_type == 3 {
            // `GD-1`: a start-group beyond the bound is a decode failure.
            if depth >= MAX_GROUP_DEPTH {
                return Err(GroupStackLimit::GroupDepthExceeded);
            }
            store_field(&mut stack, depth, decoded_tag.field_number());
            // Cannot wrap: `depth < MAX_GROUP_DEPTH`.
            depth = depth.wrapping_add(1);
            0
        } else if wire_type == 4 {
            // Cannot wrap: `depth >= 1` while a group is open.
            let top = depth.wrapping_sub(1);
            let Some(&expected) = stack.get(top) else {
                return Err(GroupStackLimit::Malformed);
            };
            if expected != decoded_tag.field_number() {
                return Err(GroupStackLimit::Malformed);
            }
            depth = top;
            0
        } else if let Some(size) = skip_value(wire_type, body) {
            size
        } else {
            return Err(GroupStackLimit::Malformed);
        };
        // Cannot wrap: every step stays within `bytes`.
        offset = offset.wrapping_add(key_len).wrapping_add(skipped);
        if depth == 0 {
            return Ok(offset);
        }
    }
    Err(GroupStackLimit::Malformed)
}
