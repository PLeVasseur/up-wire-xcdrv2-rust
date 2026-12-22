<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-xcdrv2-rust (proven from scratch)

The appendable little-endian XCDR2 wire codec for [uProtocol](https://github.com/eclipse-uprotocol)
in Rust: the eleven fixed-width primitives, alignment gaps, little-endian scalars, the DHEADER
frame with its trailing padding, setup bounds and the structural decode checks, grown slice by
slice with machine-checked evidence. Any dependency on the wire-format-agnostic `up-rust` core
points one way: `up-rust` never depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** No qualified
toolchain build, ECU silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-xcdrv2`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, no external dependencies, its own `Cargo.lock`. Allocation-free XCDR2 primitives, bounds, encoding and decoding. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification. |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with a production mutant, a static target ELF audit, and
QEMU smoke runs on the targets the harness has a machine for (`QEMU_EMULATED_ONLY`).
