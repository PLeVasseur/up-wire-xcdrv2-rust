// SPDX-License-Identifier: Apache-2.0
use up_core::WireFormatId;
use up_wire_xcdrv2::{
    CodecBounds, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Encoded, Xcdr2Primitive, Xcdr2Wire,
};

fn mutate_private_invariants() {
    let mut encoded = Xcdr2Encoded::new(0).unwrap();
    encoded.delimiter = u64::MAX;

    let wire = Xcdr2Wire::new(CodecBounds { max_size: 8 }, &[]).unwrap();
    let mut class = wire.size_class();
    class.frame_length = 0;

    let mut scalar = Xcdr2Primitive::U8.encode_unsigned(1).unwrap();
    scalar.width = 9;

    let mut buf = Xcdr2BodyBuf::<8>::new();
    buf.len = 9;

    let mut codec = Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap();
    codec.format = WireFormatId(0x0001);
}

fn main() {
    mutate_private_invariants();
}
