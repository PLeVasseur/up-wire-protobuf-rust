<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-protobuf-rust (proven from scratch)

The protobuf wire binding for [uProtocol](https://github.com/eclipse-uprotocol) in Rust, grown
slice by slice with machine-checked evidence. It depends one way on the wire-format-agnostic
`up-rust` core; `up-rust` never depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** No qualified
toolchain build, ECU silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-protobuf-core`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, its own `Cargo.lock`. Bounded, allocation-free protobuf wire primitives and the `UUID` / `UStatus` codecs. Its only dependency is `up-core` from `PLeVasseur/up-rust`, pinned to C6 (`bb4a7fd0`). |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification. |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with a production mutant, and a static ELF audit of a probe
image on `thumbv7em`, `riscv32imac` and `armv8r`. A smoke run executes on `thumbv7em` and
`riscv32imac` under QEMU only (`QEMU_EMULATED_ONLY`). No `armv8r` code is executed.
