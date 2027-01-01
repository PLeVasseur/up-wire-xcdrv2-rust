// SPDX-License-Identifier: Apache-2.0
use up_wire_xcdrv2::{CodecBounds, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};

fn require_copy<T: Copy>(_: T) {}
fn require_clone<T: Clone>(_: T) {}

fn main() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let frame = [0, 9, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0];
    let body = wire.decoder().decode(&frame).unwrap();

    require_copy(body.members());
    require_clone(body.members());
}
