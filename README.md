# up-wire-xcdrv2-rust

Typed fixed-field `XcdrV2Wire` payload codec for uProtocol.

`#[derive(up_wire_xcdrv2::XcdrV2Type)]` maps an external named-field struct
whose fields are fixed-size scalars or fixed arrays into little-endian
PLAIN_CDR2 bytes. The crate also retains the constrained `VehicleSignalV1`
fixture and uses only public `up-rust` selected-wire traits and uframe-fields
metadata APIs.

Metadata layout identity is supplied by `UFrameFieldsMetadataCodec`, not the
wire marker. Build metadata context from both selected wire and codec; the
[identity guide](docs/decoder-and-identity.md) shows the current contract. Payload
goldens and canonical metadata bytes are unchanged by this API separation.

## Deployment identity

Selecting `XcdrV2Wire` opts into this profile's deployment-private payload encoding
`0xF001` for the constrained PLAIN_CDR2 contract above. Peers must agree to that
assignment and reserve it consistently with all other private encodings, including
native-profile tables. It is not a public uProtocol registry allocation.

Use the typed `XCDR_V2_PAYLOAD_ENCODING` constant; the numeric
`XCDR_V2_ENCODING_ID` alias is deprecated. Private production formats may keep
their assignments long-term under explicit peer agreement.

Native structural type tokens are separate metadata and are not produced by
this serialized payload codec.

Dynamic strings, vectors, optionals, unions, and broad XTypes/codegen support
remain intentionally unsupported.

## Decoder and wire identity guide

The [decoder and identity chapter](docs/decoder-and-identity.md), also rendered
as `up_wire_xcdrv2::guide`, describes the pre-reserve fixed-array extent checks,
reader limit and measured allocation regressions. Payload and wire/family/layout
IDs are separate namespaces recorded in one deployment agreement. This wire uses
registered first-wave SDK identities; private alternatives require literal
matching before exposure. Provisional wire/native conventions are not global
registry assignments. The broader specification remains deferred.

Public documentation is enforced with `missing_docs = "deny"` in the codec and
derive crate; the guide example is compiled by `cargo test --doc`.
Exact per-request allocation evidence uses the test-only `tracking-allocator`
0.4.0 dependency (MPL-2.0). It is not linked into the production codec.

## Version and validation

The codec and derive crate are version `0.1.0`, with Rust 1.88 as their minimum
supported version. Both forbid unsafe code. Current-compiler UI tests check derive
diagnostics; the MSRV checks compilation, runtime behavior and documentation without
using another compiler's diagnostic text. The [decoder guide](docs/decoder-and-identity.md)
describes typed rejection and validation commands.

Metadata callers use `UFrameFieldsMetadataCodec` and the SDK's root exports.
The removed `PreparedTxLoanSpec` is not required to encode payloads into caller
storage: use `EncodePayload::payload_layout`/`encode_payload`, with metadata encoded
by the selected metadata codec. Heap-backed conformance buffers demonstrate that
API, not native shared-memory delivery.

This unpublished selected-wire API and representation profile are provisional.
Peers must explicitly select compatible versions; incompatible representation
changes require a new version and coordinated migration. Private payload ID F001
and the fixture's existing wire bytes remain unchanged.
