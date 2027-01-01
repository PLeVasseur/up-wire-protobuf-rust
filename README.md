<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-protobuf-rust (proven from scratch)

The protobuf wire binding for [uProtocol](https://github.com/eclipse-uprotocol) in Rust, grown
slice by slice with machine-checked evidence. It depends one way on the wire-format-agnostic
`up-rust` core; `up-rust` never depends on this repository.

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

No qualified toolchain build, ECU silicon, or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-protobuf-core`: Rust Edition 2021, MSRV 1.89, `#![no_std]`, `#![forbid(unsafe_code)]`, its own `Cargo.lock`. Bounded, allocation-free protobuf wire primitives (including canonical varint decoding), validated RFC 9562 UUIDv7, `UStatus`, `UUri` (`UriDescriptor::{Current, PackedAdapter}`), `UAttributes`, and `UMessage` codecs, plus `OwnedMessage` and `up_core::WireCodec` implementations (`ProtobufUuidCodec`, `ProtobufStatusCodec`, `ProtobufUUriCodec`, `ProtobufAttributesCodec`, `ProtobufMessageCodec`). Its only dependency is `up-core` from `PLeVasseur/up-rust`, pinned to `6a5c2672`. |
| `qm/` | Standalone Edition 2024 QM workspace (`std`, non-ASIL, `UNPROVED_IN_AENEAS`, MSRV 1.89, `#![forbid(unsafe_code)]`, separate `Cargo.lock`) with `up-wire-protobuf`: hosts the `ProtobufAttributesCodec` adapter implementing `up_rust::WireEncoder<up_rust::UAttributes>` and `up_rust::WireDecoder<up_rust::UAttributes>` (satisfying `up_rust::AttributesCodec`) over `up-wire-protobuf-core` and pinned `up-rust` (`6a5c2672`). |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the live pinned `up-spec-lean4` `v0.12.1` (`ef16835a`) specification, plus the standalone `up-wire-protobuf-drt` Lean 4 DRT oracle (`proofs/drt/Drt.lean`, outside `UpWireProtobufCoreAllProofs` and `defaultTargets`). |
| `verification/` | Bare-metal ELF audit probe (`verification/elf/probe.rs`) and QEMU smoke harness (`verification/elf/smoke.rs`) for `up-elf-check`, and the standalone zero-third-party-dep Rust-vs-Lean DRT diagnostic lane (`verification/diagnostics/drt/`). |

## Verification

CI (`.github/workflows/ci.yml`) runs stock Rust checks on `safety-core/` (`rustfmt`, `clippy -D warnings`, unit/integration/doctests, `cargo deny`, `rustdoc`, and 5-ISA `up-elf-check` + `QEMU_EMULATED_ONLY` smoke across `thumbv7em`, `riscv32imac`, `aarch64`, `armv7r`, and `armv8r` within a 4096 B stack budget), stock QM checks on `qm/` (`rustfmt`, `clippy --all-targets -D warnings`, debug and `--release` tests, `rustdoc -D warnings`, and full `cargo deny check`), `trybuild` UI tests (`verification/diagnostics/ui-tests/`), and stock Lean checks (`lake --no-cache --wfail build`, `up-lean-check --non-neutral`, `nanoda_bin` kernel replay with unpermitted axioms as hard errors, `lake check --paranoid`, `lake comparator`, and live 700-vector Rust-vs-Lean DRT cross-checking plus comparator and live-oracle negative controls via `up-wire-protobuf-drt`).
