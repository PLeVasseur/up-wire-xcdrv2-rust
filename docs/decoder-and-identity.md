# Decoder allocation and deployment identity

The payload encoding is `XCDR_V2_PAYLOAD_ENCODING`, a typed `PayloadEncoding`
with value `0xF001`. `XCDR_V2_ENCODING_ID` remains a deprecated numeric alias.
Production deployments may use private encodings permanently when peers agree
on their meaning and reserve them consistently in the deployment agreement.

Payload encoding and selected wire/family/layout identity are separate
namespaces. The payload private band does not assign wire identities. This
wire uses the SDK's registered first-wave XCDRv2 wire/family and uframe-fields
layout identities. Registered pairs may use compact references; a private
replacement requires literal agreement before typed exposure. Record both
namespaces in the same deployment agreement, without treating a compact alias
as global identity. The broader wire/native profile specification remains
deferred; provisional implementation conventions are not registry assignments.

Metadata layout belongs to the configured metadata codec, not `XcdrV2Wire`.
Construct context with
`UWireMetadataContext::from_wire::<XcdrV2Wire, UFrameFieldsMetadataCodec>()`.
This combines the wire/family with the codec's layout identity without changing
the canonical metadata or PLAIN_CDR2 payload bytes. This fixed serialized codec
does not require a native profile agreement.

## Fixed-array decoding

The public payload entry checks the type's exact encoded length. The hidden
derive helper independently checks `count * encoded_element_size`, initial
alignment padding, and the resulting end offset with checked arithmetic before
reserving a fixed array's temporary vector. Each field read still checks its
actual range and scalar validity. Truncated helper input cannot justify a large
array allocation simply because the application type declares one.
Fixed-width scalar decoding returns `UWireError::InvalidPayload` for truncated
input or a failed byte-array conversion; it does not rely on a conversion panic.

For supported scalars, output element storage is justified by the corresponding
encoded bytes. Nested fixed arrays can use temporary storage at each trusted
type nesting level. This is not a general dynamic CDR decoder: strings,
sequences, optionals, unions and mutable/appendable type evolution remain
unsupported. Reader decode retains the caller's explicit `PayloadDecodeLimit`
and the exact fixed-schema length checks.

```rust
use up_rust::{DecodePayload, EncodePayload, PayloadCodecIdentity};
use up_wire_xcdrv2::{XcdrV2Type, XcdrV2Wire, XCDR_V2_PAYLOAD_ENCODING};

#[derive(Debug, PartialEq, XcdrV2Type)]
struct Sample {
    values: [u32; 4],
}
let sample = Sample { values: [1, 2, 3, 4] };
let bytes = XcdrV2Wire::encode_payload_owned(&sample)?;
let decoded: Sample = XcdrV2Wire::decode_payload(&bytes)?;
assert_eq!(decoded, sample);
assert_eq!(XcdrV2Wire::encoding(), XCDR_V2_PAYLOAD_ENCODING);
# Ok::<(), up_rust::UWireError>(())
```

## Allocation regression checks

`tests/allocation_bounds.rs` measures actual allocation requests and peak live
bytes for hostile/truncated helper input and valid aligned/empty arrays.
The hostile 32,768-element array over four input bytes must stay below 4 KiB
of diagnostic allocation. Fixtures are built before measurement; results are
dropped before it ends. A test-only `tracking-allocator` observer records count,
total requested bytes, exact largest request and peak live requested bytes for
the measurement's allocation group. Instrumentation headers are excluded from
requested sizes. Its known-allocation regression distinguishes these statistics
and ignores storage created before measurement. No production allocation budget is
introduced. Payload golden bytes remain the compatibility oracle.

## Developer checks

Run `cargo +1.95.0 fmt --all -- --check`, strict Clippy, all-target tests and strict
docs/doctests with `--locked --workspace --all-features`. Run the same runtime tests on Rust
1.88 using `--lib --test xcdrv2_wire --test allocation_bounds`, and separately
check all targets. Compiler-diagnostic UI tests belong to Rust 1.95.0 only.
The derive crate's manifest under `macros/` belongs to the same workspace and uses
the root lockfile; workspace checks cover both crates.

`python3 tools/ci/check_headers.py` verifies the Eclipse Rust-file headers. The
dependency policy allows the test-only tracking allocator's MPL-2.0 license
explicitly. Prepare dependency/advisory caches separately, then run
`cargo deny --offline --locked --all-features check`. No native middleware setup
is needed for this serialized codec's tests.
