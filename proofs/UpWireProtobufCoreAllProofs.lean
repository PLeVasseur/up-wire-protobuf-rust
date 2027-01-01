-- SPDX-License-Identifier: Apache-2.0
import UpWireProtobufCore.Headline
import UpWireProtobufCore.Witness

/-!
# Release Leaf Umbrella — `UpWireProtobufCoreAllProofs`

Combines `UpWireProtobufCore.Headline` (direct semantic refinement theorems for every extracted
function in `up-wire-protobuf-core` against live `up-spec-lean4` `v0.12.1`
`UPProtocol.Spec.Basics.{UUID,UStatus,UUri,UAttributes}` and `UPProtocol.Spec.Wires.Protobuf`) and
`UpWireProtobufCore.Witness` (concrete non-vacuity witnesses for every headline theorem).
-/
