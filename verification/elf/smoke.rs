// SPDX-License-Identifier: Apache-2.0
//! QEMU smoke for up-wire-xcdrv2 C2: the slice's unit tests (scalar round trips, gaps and
//! padding, sizes, body length and extent, setup refusals in order, header layout, encode and
//! decode with gaps and tail, empty declarations, refusals that write nothing, ordered decode
//! checks, equality) ported to a no_std `check(name, ok)` callback through the public API only,
//! plus exhaustive sweeps of the primitive width/gap/padding table, scalar encode/decode, frame
//! headers and one-octet corruptions of a valid frame, each with its exact outcome. Executed only
//! under emulation (QEMU_EMULATED_ONLY).

use up_core::wire::{decode_framed, encode_framed, NoEnvelope, WireCodec};
use up_core::{UStatusCode, WireFormatId};
use up_wire_xcdrv2::{
    padding, CodecBounds, ScalarError, SetupError, SizeClass, Xcdr2BodyBuf, Xcdr2Codec,
    Xcdr2Encoded, Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire, XCDR2_FORMAT_ID_MAX,
    XCDR2_FORMAT_ID_MIN,
};

type Check<'a> = &'a mut dyn FnMut(&'static str, bool);

const BOUNDS: CodecBounds = CodecBounds { max_size: 4096 };

/// Every primitive with its width, largest legal bits and smallest refused bits.
const ALL: [(Xcdr2Primitive, usize, u64, Option<u64>); 11] = [
    (Xcdr2Primitive::I8, 1, 0xff, Some(0x100)),
    (Xcdr2Primitive::U8, 1, 0xff, Some(0x100)),
    (Xcdr2Primitive::I16, 2, 0xffff, Some(0x1_0000)),
    (Xcdr2Primitive::U16, 2, 0xffff, Some(0x1_0000)),
    (Xcdr2Primitive::I32, 4, 0xffff_ffff, Some(0x1_0000_0000)),
    (Xcdr2Primitive::U32, 4, 0xffff_ffff, Some(0x1_0000_0000)),
    (Xcdr2Primitive::I64, 8, u64::MAX, None),
    (Xcdr2Primitive::U64, 8, u64::MAX, None),
    (Xcdr2Primitive::F32, 4, 0xffff_ffff, Some(0x1_0000_0000)),
    (Xcdr2Primitive::F64, 8, u64::MAX, None),
    (Xcdr2Primitive::Boolean, 1, 1, Some(2)),
];

fn refused<T>(r: Result<T, SetupError>, expected: SetupError) -> bool {
    match r {
        Ok(_) => false,
        Err(e) => e == expected,
    }
}

fn smoke_scalars(check: Check<'_>) {
    for (kind, width, top, refusal) in ALL {
        check("width", kind.width() == width as u64);
        match kind.encode_scalar(top) {
            Ok(element) => {
                let octets = element.as_bytes();
                check("element width", octets.len() == width);
                check("decode widest", kind.decode_scalar(octets) == Ok(top));
                check(
                    "decode short",
                    kind.decode_scalar(&octets[1..]) == Err(ScalarError::LengthMismatch),
                );
                check(
                    "decode eight",
                    width == 8
                        || kind.decode_scalar(&top.to_le_bytes())
                            == Err(ScalarError::LengthMismatch),
                );
            }
            Err(_) => check("widest legal", false),
        }
        if let Some(bits) = refusal {
            check(
                "encode refused",
                kind.encode_scalar(bits) == Err(ScalarError::OutOfRange),
            );
            check("admits refused", !kind.admits(bits));
        }
    }
    check(
        "u32 little endian",
        Xcdr2Primitive::U32
            .encode_scalar(0x0403_0201)
            .is_ok_and(|e| e.as_bytes() == [1, 2, 3, 4]),
    );
    check(
        "boolean octet 2",
        Xcdr2Primitive::Boolean.decode_scalar(&[2]) == Err(ScalarError::OutOfRange),
    );
    check(
        "i16 bit pattern",
        Xcdr2Primitive::I16.decode_scalar(&[0xfe, 0xff]) == Ok(0xfffe),
    );
    // Sweep: every primitive, 64 bit patterns spread over all widths, raw, signed and unsigned.
    for (kind, width, top, _) in ALL {
        let signed = matches!(
            kind,
            Xcdr2Primitive::I8 | Xcdr2Primitive::I16 | Xcdr2Primitive::I32 | Xcdr2Primitive::I64
        );
        let unsigned = matches!(
            kind,
            Xcdr2Primitive::U8 | Xcdr2Primitive::U16 | Xcdr2Primitive::U32 | Xcdr2Primitive::U64
        );
        let mut bits: u64 = 1;
        for step in 0..64u32 {
            bits = bits.rotate_left(7) ^ u64::from(step).wrapping_mul(0x9e37_79b9);
            let fits = kind.admits(bits);
            match kind.encode_scalar(bits) {
                Ok(e) => {
                    check("sweep admits", fits && bits <= top);
                    check(
                        "sweep round trip",
                        kind.decode_scalar(e.as_bytes()) == Ok(bits),
                    );
                }
                Err(_) => check("sweep refuses", !fits && bits > top),
            }
            // A value of every magnitude, both signs.
            let value = (bits as i64) >> (step % 64);
            let limit = 1i128 << (8 * width - 1);
            let expected = if !signed {
                Err(ScalarError::KindMismatch)
            } else if (-limit..limit).contains(&i128::from(value)) {
                Ok(value)
            } else {
                Err(ScalarError::OutOfRange)
            };
            check(
                "signed round trip",
                kind.encode_signed(value)
                    .and_then(|e| kind.decode_signed(e.as_bytes()))
                    == expected,
            );
            let expected = if !unsigned {
                Err(ScalarError::KindMismatch)
            } else if fits {
                Ok(bits)
            } else {
                Err(ScalarError::OutOfRange)
            };
            check(
                "unsigned round trip",
                kind.encode_unsigned(bits)
                    .and_then(|e| kind.decode_unsigned(e.as_bytes()))
                    == expected,
            );
        }
    }
}

fn smoke_layout(check: Check<'_>) {
    let quad = [0u64, 3, 2, 1];
    for position in 0..64u64 {
        let four = quad[(position % 4) as usize];
        check("u8 gap", Xcdr2Primitive::U8.gap(position) == 0);
        check("boolean gap", Xcdr2Primitive::Boolean.gap(position) == 0);
        check("u16 gap", Xcdr2Primitive::U16.gap(position) == position % 2);
        check("u32 gap", Xcdr2Primitive::U32.gap(position) == four);
        check("f64 gap", Xcdr2Primitive::F64.gap(position) == four);
        check("padding", padding(position) == four);
    }
    check(
        "size 2x3x5",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U16, &[3, 5]).size() == Some(30),
    );
    check(
        "size scalar",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[]).size() == Some(1),
    );
    check(
        "size zero",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[2, 0])
            .size()
            .is_none(),
    );
    check(
        "size 2^32",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U64, &[1 << 29])
            .size()
            .is_none(),
    );
    check(
        "size widest",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[u32::MAX]).size()
            == Some(u64::from(u32::MAX)),
    );
    check(
        "size overflow then zero",
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[u32::MAX, u32::MAX, 0])
            .size()
            .is_none(),
    );
    let mut boolean = Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[2]);
    check("field admits", boolean.admits(&[1, 0]));
    check("field admits boolean", !boolean.admits(&[1, 2]));
    check("field admits length", !boolean.admits(&[1]));
    boolean.dimensions = &[0];
    check("field admits unsized", !boolean.admits(&[]));
}

fn smoke_setup(check: Check<'_>) {
    let fields = [
        Xcdr2Field::array(b"a", Xcdr2Primitive::Boolean, &[]),
        Xcdr2Field::array(b"b", Xcdr2Primitive::F64, &[]),
        Xcdr2Field::array(b"c", Xcdr2Primitive::I16, &[]),
    ];
    match SizeClass::new(BOUNDS, &fields) {
        Ok(class) => check(
            "body 14 extent 24",
            (class.body_length(), class.extent()) == (14, 24),
        ),
        Err(_) => check("body 14 extent 24", false),
    }
    let duplicate = [
        Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[]),
        Xcdr2Field::array(b"x", Xcdr2Primitive::U16, &[]),
    ];
    check(
        "duplicate",
        refused(
            SizeClass::new(BOUNDS, &duplicate),
            SetupError::DuplicateName,
        ),
    );
    let empty = [Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[4, 0])];
    check(
        "empty dimension",
        refused(SizeClass::new(BOUNDS, &empty), SetupError::EmptyDimension),
    );
    let mut defaulted = Xcdr2Field::array(b"x", Xcdr2Primitive::Boolean, &[2]);
    defaulted.default_bits = Some(&[1, 2]);
    check(
        "invalid default",
        refused(
            SizeClass::new(BOUNDS, &[defaulted]),
            SetupError::InvalidDefault,
        ),
    );
    defaulted.default_bits = Some(&[1, 0]);
    check(
        "valid default",
        SizeClass::new(BOUNDS, &[defaulted]).is_ok(),
    );
    let large = [Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[4089])];
    check(
        "exceeds bound",
        refused(SizeClass::new(BOUNDS, &large), SetupError::ExceedsBound),
    );
    let huge = [
        Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[u32::MAX]),
        Xcdr2Field::array(b"y", Xcdr2Primitive::U8, &[1]),
    ];
    let unbounded = CodecBounds { max_size: u64::MAX };
    check(
        "body too large",
        refused(SizeClass::new(unbounded, &huge), SetupError::BodyTooLarge),
    );
    let mut first = Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[1]);
    first.default_bits = Some(&[1, 2]);
    let ordered = [first, Xcdr2Field::array(b"y", Xcdr2Primitive::U8, &[0])];
    check(
        "member order",
        refused(SizeClass::new(BOUNDS, &ordered), SetupError::InvalidDefault),
    );
}

fn smoke_header(check: Check<'_>) {
    match Xcdr2Encoded::new(0x0102_0305) {
        Some(e) => {
            check("header", e.header() == [0, 9, 0, 3, 5, 3, 2, 1]);
            check(
                "body padding",
                (e.body_length(), e.padding()) == (0x0102_0305, 3),
            );
            check("length", e.length() == 0x0102_0310);
        }
        None => check("header", false),
    }
    match Xcdr2Encoded::new(u64::from(u32::MAX)) {
        Some(e) => {
            check(
                "widest header",
                e.header() == [0, 9, 0, 1, 0xff, 0xff, 0xff, 0xff],
            );
            check("widest length", e.length() == 4_294_967_304);
        }
        None => check("widest header", false),
    }
    check("2^32 refused", Xcdr2Encoded::new(1 << 32).is_none());
    for n in 0..256u64 {
        match Xcdr2Encoded::new(n) {
            Some(e) => {
                let h = e.header();
                check(
                    "sweep header",
                    h[..3] == [0, 9, 0] && u64::from(h[3]) == padding(n),
                );
                check(
                    "sweep dheader",
                    u64::from(u32::from_le_bytes([h[4], h[5], h[6], h[7]])) == n,
                );
                check(
                    "sweep length",
                    e.length() == 8 + n + padding(n) && e.length() % 4 == 0,
                );
            }
            None => check("sweep header", false),
        }
    }
}

fn smoke_codec(check: Check<'_>) {
    let fields = [
        Xcdr2Field::array(b"flag", Xcdr2Primitive::Boolean, &[]),
        Xcdr2Field::array(b"grid", Xcdr2Primitive::I16, &[2, 3]),
        Xcdr2Field::array(b"wide", Xcdr2Primitive::F64, &[]),
        Xcdr2Field::array(b"tail", Xcdr2Primitive::Boolean, &[3]),
    ];
    let Ok(wire) = Xcdr2Wire::new(BOUNDS, &fields) else {
        check("wire", false);
        return;
    };
    let grid = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    let wide = 0x3ff8_0000_0000_0000u64.to_le_bytes();
    let values: [&[u8]; 4] = [&[1], &grid, &wide, &[0, 1, 1]];
    let mut out = [0xaau8; 64];
    check(
        "size class",
        wire.size_class().body_length() == 27 && wire.size_class().extent() == 36,
    );
    check(
        "encode",
        wire.encoder().encode_into(&values, &mut out) == Ok(36),
    );
    let mut expected = [0u8; 36];
    for (target, octet) in expected.iter_mut().zip(
        [0u8, 9, 0, 1, 27, 0, 0, 0, 1, 0]
            .iter()
            .chain(&grid)
            .chain(&[0, 0])
            .chain(&wide)
            .chain(&[0, 1, 1, 0]),
    ) {
        *target = *octet;
    }
    let (frame, rest) = out.split_at(36);
    check("frame bytes", frame == expected);
    check("tail untouched", rest.iter().all(|o| *o == 0xaa));
    let decoder = wire.decoder();
    match decoder.decode(frame) {
        Ok(body) => {
            check("body", body.as_bytes() == &frame[8..35]);
            for (index, value) in values.iter().enumerate() {
                check("member", body.member(index) == Some(*value));
            }
            check("member past end", body.member(4).is_none());
            check("members in one pass", body.members().eq(values));
        }
        Err(_) => check("decode", false),
    }
    // Sweep: every single-octet corruption of the valid frame has one exact outcome.
    for index in 0..36usize {
        for flip in [1u8, 2, 0x80] {
            let mut bad = expected;
            bad[index] ^= flip;
            let outcome = match index {
                0..=2 => Err(Xcdr2Error::Encapsulation),
                // Upper 6 bits of octet three must be zero; low two bits give the padding count.
                3 if flip == 0x80 => Err(Xcdr2Error::Encapsulation),
                3 => Err(Xcdr2Error::LengthMismatch),
                4..=7 => Err(Xcdr2Error::LengthMismatch),
                // Alignment gaps (`9`, `22..=23`) and trailing padding (`35`) must be zero.
                9 | 22 | 23 | 35 => Err(Xcdr2Error::NonZeroPadding),
                // Boolean octets: `flag` and `tail`. Flipping bit zero swaps 0 and 1.
                8 | 32..=34 if flip != 1 => Err(Xcdr2Error::InvalidBoolean),
                _ => Ok(&bad[8..35]),
            };
            check(
                "corruption outcome",
                decoder.decode(&bad).map(|body| body.as_bytes()) == outcome,
            );
        }
    }
    // Empty declaration.
    match Xcdr2Wire::new(BOUNDS, &[]) {
        Ok(empty) => {
            check("empty fields", empty.fields().is_empty());
            check("empty extent", empty.size_class().extent() == 8);
            let mut header = [7u8; 8];
            check(
                "empty encode",
                empty.encoder().encode_into(&[], &mut header) == Ok(8),
            );
            check("empty frame", header == [0, 9, 0, 0, 0, 0, 0, 0]);
            check(
                "empty decode",
                empty.decoder().decode(&header).is_ok_and(|body| {
                    body.as_bytes().is_empty()
                        && body.member(0).is_none()
                        && body.members().next_member().is_none()
                }),
            );
        }
        Err(_) => check("empty wire", false),
    }
}

fn smoke_refusals(check: Check<'_>) {
    let fields = [Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[2])];
    let Ok(wire) = Xcdr2Wire::new(BOUNDS, &fields) else {
        check("wire", false);
        return;
    };
    let mut out = [5u8; 16];
    let invalid: [(&[&[u8]], Xcdr2Error); 4] = [
        (&[], Xcdr2Error::ValueCount),
        (&[&[1, 0], &[0]], Xcdr2Error::ValueCount),
        (&[&[1, 2]], Xcdr2Error::InvalidValue { index: 0 }),
        (&[&[1]], Xcdr2Error::InvalidValue { index: 0 }),
    ];
    for (values, error) in invalid {
        check(
            "invalid value",
            wire.encoder().encode_into(values, &mut out) == Err(error),
        );
    }
    let (short, _) = out.split_at_mut(11);
    check(
        "output too small",
        wire.encoder().encode_into(&[&[1, 0]], short) == Err(Xcdr2Error::OutputTooSmall),
    );
    check("nothing written", out.iter().all(|o| *o == 5));

    let fields = [
        Xcdr2Field::array(b"n", Xcdr2Primitive::U16, &[]),
        Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[]),
    ];
    let Ok(wire) = Xcdr2Wire::new(BOUNDS, &fields) else {
        check("wire", false);
        return;
    };
    let decoder = wire.decoder();
    let good = [0u8, 9, 0, 1, 3, 0, 0, 0, 0x34, 0x12, 1, 0];
    match decoder.decode(&good) {
        Ok(body) => {
            check("good body", body.as_bytes() == [0x34, 0x12, 1]);
            check("member 0", body.member(0) == Some(&[0x34u8, 0x12][..]));
            check("member 1", body.member(1) == Some(&[1u8][..]));
        }
        Err(_) => check("good decode", false),
    }
    let refusals: [(&[u8], Xcdr2Error); 9] = [
        (&good[..7], Xcdr2Error::Truncated),
        (
            &[1, 9, 0, 1, 3, 0, 0, 0, 0, 0, 1, 0],
            Xcdr2Error::Encapsulation,
        ),
        (
            &[0, 9, 1, 1, 3, 0, 0, 0, 0, 0, 1, 0],
            Xcdr2Error::Encapsulation,
        ),
        (
            &[0, 9, 0, 0x05, 3, 0, 0, 0, 0, 0, 1, 0],
            Xcdr2Error::Encapsulation,
        ),
        (
            &[0, 9, 0, 2, 3, 0, 0, 0, 0, 0, 1, 0],
            Xcdr2Error::LengthMismatch,
        ),
        (
            &[0, 9, 0, 3, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            Xcdr2Error::Misaligned,
        ),
        (
            &[0, 9, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0],
            Xcdr2Error::UnknownWriter,
        ),
        (
            &[0, 9, 0, 1, 3, 0, 0, 0, 0, 0, 1, 0xaa],
            Xcdr2Error::NonZeroPadding,
        ),
        (
            &[0, 9, 0, 1, 3, 0, 0, 0, 0, 0, 2, 0],
            Xcdr2Error::InvalidBoolean,
        ),
    ];
    for (frame, expected) in refusals {
        check("ordered refusal", decoder.decode(frame) == Err(expected));
    }
}

fn smoke_equality(check: Check<'_>) {
    for (i, (left, ..)) in ALL.iter().enumerate() {
        for (j, (right, ..)) in ALL.iter().enumerate() {
            check("primitive eq", (left == right) == (i == j));
        }
    }
    let setup = [
        SetupError::TooManyFields,
        SetupError::EmptyDimension,
        SetupError::InvalidDefault,
        SetupError::BodyTooLarge,
        SetupError::ExceedsBound,
        SetupError::DuplicateName,
    ];
    for (i, left) in setup.iter().enumerate() {
        for (j, right) in setup.iter().enumerate() {
            check("setup eq", (left == right) == (i == j));
        }
    }
    let codec = [
        Xcdr2Error::ValueCount,
        Xcdr2Error::InvalidValue { index: 0 },
        Xcdr2Error::InvalidValue { index: 1 },
        Xcdr2Error::OutputTooSmall,
        Xcdr2Error::Truncated,
        Xcdr2Error::Encapsulation,
        Xcdr2Error::LengthMismatch,
        Xcdr2Error::Misaligned,
        Xcdr2Error::UnknownWriter,
        Xcdr2Error::NonZeroPadding,
        Xcdr2Error::InvalidBoolean,
    ];
    for (i, left) in codec.iter().enumerate() {
        for (j, right) in codec.iter().enumerate() {
            check("codec eq", (left == right) == (i == j));
        }
    }
    check("bounds eq", BOUNDS == CodecBounds { max_size: 4096 });
    check("bounds ne", BOUNDS != CodecBounds { max_size: 4095 });
    let one = [Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[])];
    let two = [Xcdr2Field::array(b"a", Xcdr2Primitive::U16, &[])];
    match (SizeClass::new(BOUNDS, &one), SizeClass::new(BOUNDS, &two)) {
        (Ok(small), Ok(wide)) => {
            check("class eq", SizeClass::new(BOUNDS, &one) == Ok(small));
            check("class ne", small != wide);
        }
        _ => check("class", false),
    }
    check("encoded eq", Xcdr2Encoded::new(1) == Xcdr2Encoded::new(1));
    check("encoded ne", Xcdr2Encoded::new(2) != Xcdr2Encoded::new(1));
}

fn smoke_wire_codec(check: Check<'_>) {
    let fields = [
        Xcdr2Field::from(("flag", Xcdr2Primitive::Boolean)),
        Xcdr2Field::array(b"grid", Xcdr2Primitive::I16, &[2]),
    ];
    let Ok(wire) = Xcdr2Wire::new(BOUNDS, &fields) else {
        check("wire codec setup", false);
        return;
    };
    check(
        "reject public format id",
        Xcdr2Codec::<16>::new(wire, WireFormatId(1)) == Err(UStatusCode::INVALID_ARGUMENT),
    );
    check(
        "reject max+1 format id",
        Xcdr2Codec::<16>::new(wire, WireFormatId(0xFFFF)) == Err(UStatusCode::INVALID_ARGUMENT),
    );
    check(
        "reject small capacity",
        Xcdr2Codec::<5>::new(wire, WireFormatId(XCDR2_FORMAT_ID_MIN))
            == Err(UStatusCode::OUT_OF_RANGE),
    );
    let Ok(codec) = Xcdr2Codec::<16>::new(wire, WireFormatId(XCDR2_FORMAT_ID_MAX)) else {
        check("codec new", false);
        return;
    };
    check(
        "wire format id",
        codec.wire_format() == WireFormatId(XCDR2_FORMAT_ID_MAX),
    );
    let values: [&[u8]; 2] = [&[1], &[0x34, 0x12, 0x78, 0x56]];
    let mut msg = Xcdr2BodyBuf::<16>::default();
    check("body buf empty", msg.is_empty());
    check("pack body", codec.pack(&values, &mut msg).is_ok());
    check("body len 6", msg.len() == 6);
    let mut framed = [0xAAu8; 24];
    let Ok(written) = encode_framed(&codec, &NoEnvelope, &msg, &mut framed) else {
        check("encode_framed", false);
        return;
    };
    check("framed len 16", written == 16);
    check(
        "framed tail zeroed",
        framed[written..].iter().all(|b| *b == 0),
    );
    let mut decoded = Xcdr2BodyBuf::<16>::new();
    check(
        "decode_framed",
        decode_framed(&codec, &NoEnvelope, &framed[..written], &mut decoded).is_ok(),
    );
    check("roundtrip eq", decoded == msg);
    match codec.view(&decoded) {
        Ok(body) => {
            let mut members = body.members();
            check("remaining 2", members.remaining() == 2);
            check("member 0", members.next_member() == Some(&[1u8][..]));
            check("remaining 1", members.remaining() == 1);
            check(
                "member 1",
                members.next_member() == Some(&[0x34u8, 0x12, 0x78, 0x56][..]),
            );
            check("remaining 0", members.remaining() == 0);
        }
        Err(_) => check("view body", false),
    }
    let mut bad = [0u8; 16];
    bad.copy_from_slice(&framed[..16]);
    bad[9] = 0xFF;
    check(
        "fail-closed gap",
        decode_framed(&codec, &NoEnvelope, &bad, &mut decoded)
            == Err(UStatusCode::INVALID_ARGUMENT),
    );
    check("destination preserved on fail", decoded == msg);
    decoded.clear();
    check("cleared", decoded.is_empty());
}

/// Smoke entry point called by the harness-generated root.
pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    smoke_scalars(check);
    smoke_layout(check);
    smoke_setup(check);
    smoke_header(check);
    smoke_codec(check);
    smoke_refusals(check);
    smoke_equality(check);
    smoke_wire_codec(check);
}
