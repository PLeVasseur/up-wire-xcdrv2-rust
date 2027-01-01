// SPDX-License-Identifier: Apache-2.0
use up_wire_xcdrv2::{CodecBounds, MemberViews, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};

fn consume(_: MemberViews<'_, '_>) {}

fn main() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let frame = [0, 9, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0];
    let body = wire.decoder().decode(&frame).unwrap();

    let views = body.members();
    consume(views);
    let _ = views.remaining();
}
