// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::{DecodedAttributes, DecodedMessage, OwnedMessage};

fn assert_clone<T: Clone>() {}
fn assert_copy<T: Copy>() {}

fn main() {
    assert_clone::<DecodedAttributes<'_>>();
    assert_copy::<DecodedAttributes<'_>>();
    assert_clone::<DecodedMessage<'_>>();
    assert_copy::<DecodedMessage<'_>>();
    assert_clone::<OwnedMessage<8, 8, 16>>();
    assert_copy::<OwnedMessage<8, 8, 16>>();
}
