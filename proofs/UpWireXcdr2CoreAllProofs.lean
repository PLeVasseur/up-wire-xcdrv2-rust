-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Anchors

/-! Release root of the `up-wire-xcdrv2` C2 proofs.

`UpWireXcdr2Core.Headline` states, for every Rust function of `up-wire-xcdrv2` (public,
crate-visible or private) and every derived `PartialEq::eq` and `Clone`, that the extracted Aeneas
function returns successfully (no panic, overflow or divergence) and satisfies its full
postcondition against `UPProtocol.Wires.XCDR2`. The compiler-generated `Eq::assert_fields_are_eq`
returns unit and carries no claim. `UpWireXcdr2Core.Anchors` restates the headlines that speak only
in Rust terms with an added pinned-spec view, so every A01 obligation in
`verification/obligations.json` names a spec declaration. The non-vacuity witnesses are in
`UpWireXcdr2Core.Witness`. -/
