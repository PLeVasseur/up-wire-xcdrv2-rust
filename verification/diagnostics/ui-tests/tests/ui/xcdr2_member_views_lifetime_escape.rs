// SPDX-License-Identifier: Apache-2.0
use up_core::WireFormatId;
use up_wire_xcdrv2::{
    CodecBounds, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
};

fn views_outlive_frame() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let mut escaped = {
        let frame = [0, 9, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0];
        let body = wire.decoder().decode(&frame).unwrap();
        body.members()
    };
    let _ = escaped.next_member();
}

fn views_outlive_body_buf() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let codec = Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap();
    let mut escaped = {
        let mut buf = Xcdr2BodyBuf::<8>::new();
        codec.pack(&[&[1, 0]], &mut buf).unwrap();
        let view = codec.view(&buf).unwrap();
        view.members()
    };
    let _ = escaped.next();
}

fn mutate_buf_while_member_views_live() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let codec = Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap();
    let mut buf = Xcdr2BodyBuf::<8>::new();
    codec.pack(&[&[1, 0]], &mut buf).unwrap();
    let mut views = codec.view(&buf).unwrap().members();
    let first = views.next().unwrap();
    buf.clear();
    let _ = first;
}

fn main() {
    views_outlive_frame();
    views_outlive_body_buf();
    mutate_buf_while_member_views_live();
}
