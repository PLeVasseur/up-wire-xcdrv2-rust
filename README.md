<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-wire-xcdrv2-rust (proven from scratch)

The appendable little-endian XCDR2 wire codec for [uProtocol](https://github.com/eclipse-uprotocol)
in Rust: the eleven fixed-width primitives, alignment gaps, little-endian scalars, the DHEADER
frame with its trailing padding, setup bounds, structural decode checks, and an
`up_core::WireCodec` adapter (`Xcdr2Codec` / `Xcdr2BodyBuf`) composable with
`up_core::wire::{encode_framed, decode_framed, NoEnvelope}`. Any dependency on the
wire-format-agnostic `up-rust` core points one way: `up-rust` never depends on this repository.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO · QEMU_EMULATED_ONLY ·
PRODUCT_QUALIFICATION_PASS = false.** No qualified toolchain build, ECU silicon or safety case
exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-wire-xcdrv2`: Rust Edition 2021, MSRV 1.89, `#![no_std]`, `#![forbid(unsafe_code)]`, zero third-party dependencies (depends only on pinned `up-core`), its own `Cargo.lock`. Allocation-free XCDR2 primitives, bounds, encoding, decoding, and `up_core::WireCodec` adapter. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against `up-spec-lean4` pinned in `proofs/SPEC_PIN.json` (`v0.12.1`), plus the standalone `up-wire-xcdrv2-drt` Lean 4 DRT oracle (`proofs/drt/Drt.lean`, outside `UpWireXcdr2CoreAllProofs`). |
| `verification/` | Bare-metal ELF probe (`up_audit_entry`) and QEMU smoke (`up_smoke`) sources (`verification/elf/`), and the standalone Rust-vs-Lean DRT diagnostic lane (`verification/diagnostics/drt/`). |
| `deny.toml` | `cargo-deny` policy (Apache-2.0 / MIT / BSD licenses, pinned `PLeVasseur/up-rust` git source only). |

## Verification

Verification uses stock Cargo (`fmt`, `clippy --all-targets -D warnings` with and without
`--no-default-features`, `test`, `cargo deny check`, and `rustdoc -D warnings`), 5-ISA bare-metal
`up-elf-check` (`<= 4096 B` stack budget + QEMU smoke across `thumbv7em`, `riscv32imac`,
`aarch64`, `armv7r`, and `armv8r`) via `PLeVasseur/up-verify-harness/rust-stock.yml`, stock Lake
(`SPEC_PIN.json` verification, `lake --no-cache --wfail build`, `up-lean-check`, `nanoda_bin`
with `unpermitted_axiom_hard_error: true`, and `lake check --from-export --paranoid` across 6
kernels), and live Rust-vs-Lean DRT (`lake --no-cache --wfail build up-wire-xcdrv2-drt` +
`UP_WIRE_XCDRV2_DRT_REQUIRE=1 cargo +1.100.1 test --manifest-path verification/diagnostics/drt/Cargo.toml --locked -- --include-ignored`,
660 deterministic vectors plus comparator and live-oracle negative controls). See
`.github/workflows/ci.yml`.
