// SPDX-License-Identifier: Apache-2.0
use up_wire_xcdrv2::bounds::MEMBER_LIMIT;
use up_wire_xcdrv2::codec::delimiter;
use up_wire_xcdrv2::primitive::LENGTH_LIMIT;
use up_wire_xcdrv2::scalar::EncodedScalar;
use up_wire_xcdrv2::walk::MemberStep;

fn main() {
    let _ = (MEMBER_LIMIT, LENGTH_LIMIT, delimiter(&[0; 8]));
    let _: Option<&dyn MemberStep<Refusal = ()>> = None;
    let _: Option<EncodedScalar> = None;
}
