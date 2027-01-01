// SPDX-License-Identifier: Apache-2.0
use up_core::WireFormatId;
use up_wire_xcdrv2::{
    CodecBounds, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
};

fn body_outlives_frame() {
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 8 }, &[]).unwrap();
    let escaped = {
        let frame = [0, 9, 0, 0, 0, 0, 0, 0];
        wire.decoder().decode(&frame).unwrap()
    };
    let _ = escaped.as_bytes();
}

fn body_outlives_schema() {
    let frame = [0, 9, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0];
    let escaped = {
        let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
        let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
        wire.decoder().decode(&frame).unwrap()
    };
    let _ = escaped.member(0);
}

fn mutate_frame_while_body_live() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let mut frame = [0, 9, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0];
    let body = wire.decoder().decode(&frame).unwrap();
    let member = body.member(0).unwrap();
    frame[8] = 0xFF;
    let _ = (member, frame);
}

fn mutate_body_buf_while_view_live() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let codec = Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap();
    let mut buf = Xcdr2BodyBuf::<8>::new();
    codec.pack(&[&[1, 0]], &mut buf).unwrap();
    let view = codec.view(&buf).unwrap();
    buf.clear();
    let _ = view.member(0);
}

fn main() {
    body_outlives_frame();
    body_outlives_schema();
    mutate_frame_while_body_live();
    mutate_body_buf_while_view_live();
}
