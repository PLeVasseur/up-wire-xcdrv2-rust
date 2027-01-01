// SPDX-License-Identifier: Apache-2.0
use up_core::WireFormatId;
use up_wire_xcdrv2::{CodecBounds, Xcdr2Codec, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};

fn codec_outlives_fields() {
    let escaped = {
        let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
        let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
        Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap()
    };
    let _ = escaped.format();
}

fn encoder_outlives_fields() {
    let escaped = {
        let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
        let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
        wire.encoder()
    };
    let mut out = [0u8; 16];
    let _ = escaped.encode_into(&[&[1, 0]], &mut out);
}

fn main() {
    codec_outlives_fields();
    encoder_outlives_fields();
}
