// SPDX-License-Identifier: Apache-2.0
use up_wire_protobuf_core::{decode_uattributes, decode_umessage, OwnedMessage, UriDescriptor};

fn consume<T>(_value: T) {}

fn main() {
    let attrs = decode_uattributes(UriDescriptor::Current, &[]).unwrap();
    consume(attrs);
    let _ = attrs.ttl();

    let msg = decode_umessage(UriDescriptor::Current, &[]).unwrap();
    consume(msg);
    let _ = msg.payload();

    let owned = OwnedMessage::<8, 8, 16>::EMPTY;
    consume(owned);
    let _ = owned.payload();
}
