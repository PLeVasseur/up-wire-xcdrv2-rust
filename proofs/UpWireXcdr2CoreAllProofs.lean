-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Headline
import UpWireXcdr2Core.Witness

/-! Release root of the `up-wire-xcdrv2` proofs.

`UpWireXcdr2Core.Headline` states, for every Rust function of `up-wire-xcdrv2` (public,
crate-visible or private), every derived `PartialEq::eq` and `Clone`, `From<(&str, Xcdr2Primitive)>`,
`MemberViews::remaining`, and the `up_core::WireCodec` adapter (`Xcdr2Codec` / `Xcdr2BodyBuf`),
that the extracted Aeneas function returns successfully (no panic, overflow or divergence) and
satisfies its full postcondition against live `up-spec-lean4` `v0.12.1` (`UPProtocol.Wires.XCDR2`,
`UPProtocol.Wires.Rpc.isPrivateId`, `UPProtocol.Wires.Serialized.Failure.status`), including
canonical encapsulation options (`frame[2] = 0`, `frame[3] < 4`) and zero alignment-gap and
trailing padding validation. It also proves the end-to-end scalar round-trip composition
`xcdr2_primitive_scalar_roundtrip` (and its monadic pipeline form
`xcdr2_primitive_scalar_roundtrip_bind`) across all eleven primitive kinds, plus the end-to-end
`up_core::WireCodec` round-trip `xcdr2_wire_codec_roundtrip_refines`.
`UpWireXcdr2Core.Witness` supplies concrete non-vacuity witnesses for every headline theorem. -/
