// SPDX-License-Identifier: Apache-2.0
use up_core::wire::{decode_framed, encode_framed, NoEnvelope};
use up_core::{WireCodec, WireFormatId};
use up_wire_xcdrv2::{
    CodecBounds, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
};

fn encode_with_codec<C: WireCodec>(codec: &C, msg: &C::Message, out: &mut [u8]) {
    let _ = encode_framed(codec, &NoEnvelope, msg, out);
}

fn decode_with_codec<C: WireCodec>(codec: &C, frame: &[u8], out: &mut C::Message) {
    let _ = decode_framed(codec, &NoEnvelope, frame, out);
}

fn main() {
    let fields = [Xcdr2Field::scalar(b"a", Xcdr2Primitive::U16)];
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 16 }, &fields).unwrap();
    let codec8 = Xcdr2Codec::<8>::new(wire, WireFormatId(0xF000)).unwrap();
    let mut buf16 = Xcdr2BodyBuf::<16>::new();
    let mut frame = [0u8; 32];
    let mut raw_msg = 42u32;

    // Const-generic capacity mismatch on direct pack/view calls.
    let _ = codec8.pack(&[&[1, 0]], &mut buf16);
    let _ = codec8.view(&buf16);

    // Const-generic capacity mismatch and wrong Message type via up_core::WireCodec framing.
    encode_with_codec(&codec8, &buf16, &mut frame);
    decode_with_codec(&codec8, &frame, &mut buf16);
    encode_with_codec(&codec8, &raw_msg, &mut frame);
    decode_with_codec(&codec8, &frame, &mut raw_msg);

    // Non-WireCodec (Xcdr2Wire) rejected by up_core::WireCodec bound.
    let buf8 = Xcdr2BodyBuf::<8>::new();
    encode_with_codec(&wire, &buf8, &mut frame);
}
