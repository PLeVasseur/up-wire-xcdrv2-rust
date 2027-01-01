// SPDX-License-Identifier: Apache-2.0
use up_core::WireFormatId;
use up_wire_xcdrv2::{
    CodecBounds, DecodedBody, EncodedScalar, MemberViews, SizeClass, Xcdr2BodyBuf, Xcdr2Codec,
    Xcdr2Decoder, Xcdr2Encoded, Xcdr2Encoder, Xcdr2Wire,
};

fn forge_all() {
    let wire = Xcdr2Wire::new(CodecBounds { max_size: 8 }, &[]).unwrap();
    let frame = [0, 9, 0, 0, 0, 0, 0, 0];
    let body = wire.decoder().decode(&frame).unwrap();
    let sizes = wire.size_class();

    let _bad_encoded = Xcdr2Encoded { delimiter: u64::MAX };
    let _bad_size_class = SizeClass {
        delimiter: 1,
        frame_length: 0,
    };
    let _bad_wire = Xcdr2Wire { members: &[], sizes };
    let _bad_encoder = Xcdr2Encoder { wire };
    let _bad_decoder = Xcdr2Decoder { wire };
    let _bad_body = DecodedBody { wire, octets: &[] };
    let _bad_views = MemberViews {
        body,
        index: 0,
        cursor: 0,
    };
    let _bad_scalar = EncodedScalar {
        octets: [0; 8],
        width: 9,
    };
    let _bad_buf = Xcdr2BodyBuf::<8> {
        bytes: [0; 8],
        len: 9,
    };
    let _bad_codec = Xcdr2Codec::<8> {
        wire,
        format: WireFormatId(0x0001),
    };
}

fn main() {
    forge_all();
}
