// SPDX-License-Identifier: Apache-2.0
//! Unit tests for the XCDR2 primitive, bounds and codec core.

use crate::bounds::body_length;
use crate::codec::delimiter;
use crate::primitive::padding;
use crate::{
    CodecBounds, ScalarError, SetupError, SizeClass, Xcdr2Encoded, Xcdr2Error, Xcdr2Field,
    Xcdr2Primitive, Xcdr2Wire,
};

type Outcome = Result<(), &'static str>;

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

#[test]
fn every_primitive_round_trips_its_widest_pattern() -> Outcome {
    for (kind, width, top, refused) in ALL {
        assert_eq!(kind.width(), u64::try_from(width).map_err(|_| "width")?);
        let element = kind.encode_scalar(top).map_err(|_| "legal bits refused")?;
        let octets = element.as_bytes();
        assert_eq!(octets.len(), width);
        assert_eq!(kind.decode_scalar(octets), Ok(top));
        assert_eq!(
            kind.decode_scalar(octets.get(1..).ok_or("width")?),
            Err(ScalarError::LengthMismatch)
        );
        if width < 8 {
            assert_eq!(
                kind.decode_scalar(&top.to_le_bytes()),
                Err(ScalarError::LengthMismatch)
            );
        }
        if let Some(bits) = refused {
            assert_eq!(kind.encode_scalar(bits), Err(ScalarError::OutOfRange));
            assert!(!kind.admits(bits));
        }
    }
    let element = Xcdr2Primitive::U32
        .encode_scalar(0x0403_0201)
        .map_err(|_| "refused")?;
    assert_eq!(element.as_bytes(), [1, 2, 3, 4]);
    assert_eq!(
        Xcdr2Primitive::Boolean.decode_scalar(&[2]),
        Err(ScalarError::OutOfRange)
    );
    assert_eq!(Xcdr2Primitive::I16.decode_scalar(&[0xfe, 0xff]), Ok(0xfffe));
    Ok(())
}

#[test]
fn gaps_and_padding_cap_alignment_at_four() {
    let quad = [0u64, 3, 2, 1];
    for (position, (two, four)) in (0u64..16).zip([0u64, 1, 0, 1].iter().zip(quad).cycle()) {
        assert_eq!(Xcdr2Primitive::U8.gap(position), 0);
        assert_eq!(Xcdr2Primitive::Boolean.gap(position), 0);
        assert_eq!(Xcdr2Primitive::U16.gap(position), *two);
        assert_eq!(Xcdr2Primitive::U32.gap(position), four);
        assert_eq!(Xcdr2Primitive::F64.gap(position), four);
        assert_eq!(padding(position), four);
    }
}

#[test]
fn sizes_multiply_dimensions_and_refuse_overflow() {
    assert_eq!(
        Xcdr2Field::array(b"a", Xcdr2Primitive::U16, &[3, 5]).size(),
        Some(30)
    );
    assert_eq!(
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[]).size(),
        Some(1)
    );
    assert_eq!(
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[2, 0]).size(),
        None
    );
    assert_eq!(
        Xcdr2Field::array(b"a", Xcdr2Primitive::U64, &[1 << 29]).size(),
        None
    );
    let widest = Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[u32::MAX]);
    assert_eq!(widest.size(), Some(u64::from(u32::MAX)));
    let overflow = Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[u32::MAX, u32::MAX, 0]);
    assert_eq!(overflow.size(), None);
}

#[test]
fn body_length_counts_internal_alignment_only() -> Outcome {
    let fields = [
        Xcdr2Field::array(b"a", Xcdr2Primitive::Boolean, &[]),
        Xcdr2Field::array(b"b", Xcdr2Primitive::F64, &[]),
        Xcdr2Field::array(b"c", Xcdr2Primitive::I16, &[]),
    ];
    // 1 + 3 gap + 8 + 0 gap + 2 = 14; the final padding of 2 is excluded.
    assert_eq!(body_length(&fields, 3), Some(14));
    let class = SizeClass::new(BOUNDS, &fields).map_err(|_| "refused")?;
    assert_eq!((class.body_length(), class.extent()), (14, 24));
    assert_eq!(body_length(&[], 0), Some(0));
    assert_eq!(body_length(&fields, 0), Some(0));
    assert_eq!(body_length(&fields, 1), Some(1));
    assert_eq!(body_length(&fields, 2), Some(12));
    let empty = [Xcdr2Field::array(b"z", Xcdr2Primitive::U8, &[0])];
    assert_eq!(body_length(&empty, 1), None);
    let huge = [
        Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[u32::MAX]),
        Xcdr2Field::array(b"y", Xcdr2Primitive::U8, &[1]),
    ];
    assert_eq!(body_length(&huge, 1), Some(u64::from(u32::MAX)));
    assert_eq!(body_length(&huge, 2), None);
    Ok(())
}

#[test]
fn setup_refuses_each_declaration_defect() {
    let duplicate = [
        Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[]),
        Xcdr2Field::array(b"x", Xcdr2Primitive::U16, &[]),
    ];
    let refused = SizeClass::new(BOUNDS, &duplicate);
    assert_eq!(refused, Err(SetupError::DuplicateName));
    // The repeated name need not be next to the first one.
    let apart = [
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[]),
        Xcdr2Field::array(b"b", Xcdr2Primitive::U8, &[]),
        Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[]),
    ];
    let refused = SizeClass::new(BOUNDS, &apart);
    assert_eq!(refused, Err(SetupError::DuplicateName));
    let empty = [Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[4, 0])];
    let refused = SizeClass::new(BOUNDS, &empty);
    assert_eq!(refused, Err(SetupError::EmptyDimension));
    let mut defaulted = Xcdr2Field::array(b"x", Xcdr2Primitive::Boolean, &[2]);
    defaulted.default_bits = Some(&[1, 2]);
    let refused = SizeClass::new(BOUNDS, &[defaulted]);
    assert_eq!(refused, Err(SetupError::InvalidDefault));
    defaulted.default_bits = Some(&[1, 0]);
    assert!(SizeClass::new(BOUNDS, &[defaulted]).is_ok());
    let large = [Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[4089])];
    let refused = SizeClass::new(BOUNDS, &large);
    assert_eq!(refused, Err(SetupError::ExceedsBound));
    let huge = [
        Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[u32::MAX]),
        Xcdr2Field::array(b"y", Xcdr2Primitive::U8, &[1]),
    ];
    let unbounded = CodecBounds { max_size: u64::MAX };
    let refused = SizeClass::new(unbounded, &huge);
    assert_eq!(refused, Err(SetupError::BodyTooLarge));
    // A zero dimension in a later member outranks an invalid default in an earlier one only
    // when the earlier member passes: members are checked one after the other.
    let mut first = Xcdr2Field::array(b"x", Xcdr2Primitive::U8, &[1]);
    first.default_bits = Some(&[1, 2]);
    let ordered = [first, Xcdr2Field::array(b"y", Xcdr2Primitive::U8, &[0])];
    let refused = SizeClass::new(BOUNDS, &ordered);
    assert_eq!(refused, Err(SetupError::InvalidDefault));
}

#[test]
fn header_carries_delimiter_lsb_first_and_padding_count() -> Outcome {
    let encoded = Xcdr2Encoded::new(0x0102_0305).ok_or("refused")?;
    assert_eq!(encoded.header(), [0, 9, 0, 3, 5, 3, 2, 1]);
    assert_eq!((encoded.body_length(), encoded.padding()), (0x0102_0305, 3));
    assert_eq!(encoded.length(), 0x0102_0310);
    assert_eq!(delimiter(&encoded.header()), 0x0102_0305);
    let widest = Xcdr2Encoded::new(u64::from(u32::MAX)).ok_or("refused")?;
    assert_eq!(widest.header(), [0, 9, 0, 1, 0xff, 0xff, 0xff, 0xff]);
    assert_eq!(widest.length(), 4_294_967_304);
    assert!(Xcdr2Encoded::new(1 << 32).is_none());
    Ok(())
}

#[test]
fn encode_then_decode_round_trips_with_gaps_and_tail() -> Outcome {
    let fields = [
        Xcdr2Field::array(b"flag", Xcdr2Primitive::Boolean, &[]),
        Xcdr2Field::array(b"grid", Xcdr2Primitive::I16, &[2, 3]),
        Xcdr2Field::array(b"wide", Xcdr2Primitive::F64, &[]),
        Xcdr2Field::array(b"tail", Xcdr2Primitive::Boolean, &[3]),
    ];
    let wire = Xcdr2Wire::new(BOUNDS, &fields).map_err(|_| "refused")?;
    let grid = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    let wide = 1.5f64.to_bits().to_le_bytes();
    let values: [&[u8]; 4] = [&[1], &grid, &wide, &[0, 1, 1]];
    let mut out = [0xAAu8; 64];
    let used = wire.encoder().encode_into(&values, &mut out);
    // flag 1, gap 1, grid 12 (to 14), gap 2, wide 8 (to 24), tail 3 = 27, padding 1.
    assert_eq!(wire.size_class().body_length(), 27);
    assert_eq!(used, Ok(36));
    let (frame, rest) = out.split_at(36);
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
    assert_eq!(frame, expected);
    assert!(rest.iter().all(|octet| *octet == 0xAA));
    let decoder = wire.decoder();
    let body = decoder.decode(frame).map_err(|_| "refused")?;
    assert_eq!(body.as_bytes(), frame.get(8..35).ok_or("body")?);
    for (index, value) in values.iter().enumerate() {
        assert_eq!(body.member(index), Some(*value));
    }
    assert_eq!(body.member(4), None);
    assert!(body.members().eq(values));
    Ok(())
}

#[test]
fn empty_declaration_encodes_header_only() -> Outcome {
    let wire = Xcdr2Wire::new(BOUNDS, &[]).map_err(|_| "refused")?;
    assert_eq!(wire.fields().len(), 0);
    assert_eq!(wire.size_class().extent(), 8);
    let mut out = [7u8; 8];
    assert_eq!(wire.encoder().encode_into(&[], &mut out), Ok(8));
    assert_eq!(out, [0, 9, 0, 0, 0, 0, 0, 0]);
    let body = wire.decoder().decode(&out).map_err(|_| "refused")?;
    assert_eq!(body.as_bytes(), []);
    assert_eq!(body.member(0), None);
    Ok(())
}

#[test]
fn encoder_refuses_without_writing() -> Outcome {
    let fields = [Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[2])];
    let wire = Xcdr2Wire::new(BOUNDS, &fields).map_err(|_| "refused")?;
    let mut out = [5u8; 16];
    let invalid: [(&[&[u8]], Xcdr2Error); 4] = [
        (&[], Xcdr2Error::ValueCount),
        (&[&[1, 0], &[0]], Xcdr2Error::ValueCount),
        (&[&[1, 2]], Xcdr2Error::InvalidValue { index: 0 }),
        (&[&[1]], Xcdr2Error::InvalidValue { index: 0 }),
    ];
    for (values, error) in invalid {
        assert_eq!(wire.encoder().encode_into(values, &mut out), Err(error));
    }
    let (short, _) = out.split_at_mut(11);
    let refused = wire.encoder().encode_into(&[&[1, 0]], short);
    assert_eq!(refused, Err(Xcdr2Error::OutputTooSmall));
    assert!(out.iter().all(|octet| *octet == 5));
    Ok(())
}

#[test]
fn decoder_runs_checks_in_order() -> Outcome {
    let fields = [
        Xcdr2Field::array(b"n", Xcdr2Primitive::U16, &[]),
        Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[]),
    ];
    let wire = Xcdr2Wire::new(BOUNDS, &fields).map_err(|_| "refused")?;
    let decoder = wire.decoder();
    let good = [0u8, 9, 0, 1, 3, 0, 0, 0, 0x34, 0x12, 1, 0];
    let body = decoder.decode(&good).map_err(|_| "refused")?;
    assert_eq!(body.as_bytes(), [0x34, 0x12, 1]);
    assert_eq!(body.member(0), Some(&[0x34u8, 0x12][..]));
    assert_eq!(body.member(1), Some(&[1u8][..]));
    let (truncated, _) = good.split_at(7);
    let refused: [(&[u8], Xcdr2Error); 9] = [
        (truncated, Xcdr2Error::Truncated),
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
            &[0, 9, 0, 1, 3, 0, 0, 0, 0, 0, 1, 0xAA],
            Xcdr2Error::NonZeroPadding,
        ),
        (
            &[0, 9, 0, 1, 3, 0, 0, 0, 0, 0, 2, 0],
            Xcdr2Error::InvalidBoolean,
        ),
    ];
    for (frame, expected) in refused {
        assert_eq!(decoder.decode(frame), Err(expected));
    }
    // Nonzero internal alignment gap octets are refused as NonZeroPadding.
    let gapped_fields = [
        Xcdr2Field::array(b"b", Xcdr2Primitive::Boolean, &[]),
        Xcdr2Field::array(b"n", Xcdr2Primitive::U16, &[]),
    ];
    let gapped_wire = Xcdr2Wire::new(BOUNDS, &gapped_fields).map_err(|_| "refused")?;
    let bad_gap = [0u8, 9, 0, 0, 4, 0, 0, 0, 1, 0xFF, 0x34, 0x12];
    assert_eq!(
        gapped_wire.decoder().decode(&bad_gap),
        Err(Xcdr2Error::NonZeroPadding)
    );
    Ok(())
}

#[test]
fn equality_is_value_identity() -> Outcome {
    // `ALL` lists each primitive once, so equal positions mean equal variants.
    for (i, (left, ..)) in ALL.iter().enumerate() {
        for (j, (right, ..)) in ALL.iter().enumerate() {
            assert_eq!(left == right, i == j);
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
            assert_eq!(left == right, i == j);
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
            assert_eq!(left == right, i == j);
        }
    }
    assert_eq!(BOUNDS, CodecBounds { max_size: 4096 });
    assert_ne!(BOUNDS, CodecBounds { max_size: 4095 });
    let one = [Xcdr2Field::array(b"a", Xcdr2Primitive::U8, &[])];
    let two = [Xcdr2Field::array(b"a", Xcdr2Primitive::U16, &[])];
    let small = SizeClass::new(BOUNDS, &one).map_err(|_| "refused")?;
    let wide = SizeClass::new(BOUNDS, &two).map_err(|_| "refused")?;
    assert_eq!(SizeClass::new(BOUNDS, &one), Ok(small));
    assert_ne!(small, wide);
    assert_eq!(Xcdr2Encoded::new(1), Xcdr2Encoded::new(1));
    assert_ne!(Xcdr2Encoded::new(2), Xcdr2Encoded::new(1));
    Ok(())
}

#[test]
fn scalar_roundtrip_preserves_signed_zero_and_nan_payload_bits() -> Outcome {
    let f32_cases: [(u32, [u8; 4]); 7] = [
        (0.0_f32.to_bits(), [0x00, 0x00, 0x00, 0x00]),
        ((-0.0_f32).to_bits(), [0x00, 0x00, 0x00, 0x80]),
        (0x7fc0_1234, [0x34, 0x12, 0xc0, 0x7f]),
        (0xffc0_cafe, [0xfe, 0xca, 0xc0, 0xff]),
        (0x7f80_0001, [0x01, 0x00, 0x80, 0x7f]),
        (0xff80_5a5a, [0x5a, 0x5a, 0x80, 0xff]),
        (0x0000_0001, [0x01, 0x00, 0x00, 0x00]),
    ];
    for (bits, expected_le) in f32_cases {
        let wide = u64::from(bits);
        let encoded = Xcdr2Primitive::F32
            .encode_scalar(wide)
            .map_err(|_| "f32 bits refused")?;
        assert_eq!(encoded.as_bytes(), expected_le);
        assert_eq!(
            Xcdr2Primitive::F32.decode_scalar(encoded.as_bytes()),
            Ok(wide)
        );
    }
    let pos_zero_f32 = Xcdr2Primitive::F32
        .encode_scalar(u64::from(0.0_f32.to_bits()))
        .map_err(|_| "f32 +0.0 refused")?;
    let neg_zero_f32 = Xcdr2Primitive::F32
        .encode_scalar(u64::from((-0.0_f32).to_bits()))
        .map_err(|_| "f32 -0.0 refused")?;
    assert_ne!(pos_zero_f32.as_bytes(), neg_zero_f32.as_bytes());
    assert_eq!(
        Xcdr2Primitive::F32.encode_scalar(0x1_0000_0000),
        Err(ScalarError::OutOfRange)
    );

    let f64_cases: [(u64, [u8; 8]); 7] = [
        (
            0.0_f64.to_bits(),
            [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
        ),
        (
            (-0.0_f64).to_bits(),
            [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
        ),
        (
            0x7ff8_0012_3456_789a,
            [0x9a, 0x78, 0x56, 0x34, 0x12, 0x00, 0xf8, 0x7f],
        ),
        (
            0xfff8_fedc_ba98_7654,
            [0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe, 0xf8, 0xff],
        ),
        (
            0x7ff0_0000_0000_0001,
            [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf0, 0x7f],
        ),
        (
            0xfff0_0000_0000_a55a,
            [0x5a, 0xa5, 0x00, 0x00, 0x00, 0x00, 0xf0, 0xff],
        ),
        (
            0x0000_0000_0000_0001,
            [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
        ),
    ];
    for (bits, expected_le) in f64_cases {
        let encoded = Xcdr2Primitive::F64
            .encode_scalar(bits)
            .map_err(|_| "f64 bits refused")?;
        assert_eq!(encoded.as_bytes(), expected_le);
        assert_eq!(
            Xcdr2Primitive::F64.decode_scalar(encoded.as_bytes()),
            Ok(bits)
        );
    }
    let pos_zero_f64 = Xcdr2Primitive::F64
        .encode_scalar(0.0_f64.to_bits())
        .map_err(|_| "f64 +0.0 refused")?;
    let neg_zero_f64 = Xcdr2Primitive::F64
        .encode_scalar((-0.0_f64).to_bits())
        .map_err(|_| "f64 -0.0 refused")?;
    assert_ne!(pos_zero_f64.as_bytes(), neg_zero_f64.as_bytes());
    Ok(())
}

#[test]
fn scalar_roundtrip_covers_all_eleven_kinds_limits_and_endianness() -> Outcome {
    let raw_cases: [(Xcdr2Primitive, u64, &[u8]); 14] = [
        (
            Xcdr2Primitive::I8,
            u64::from(i8::MIN.cast_unsigned()),
            &[0x80],
        ),
        (
            Xcdr2Primitive::I8,
            u64::from(i8::MAX.cast_unsigned()),
            &[0x7f],
        ),
        (Xcdr2Primitive::U8, u64::from(u8::MIN), &[0x00]),
        (Xcdr2Primitive::U8, u64::from(u8::MAX), &[0xff]),
        (
            Xcdr2Primitive::I16,
            u64::from(i16::MIN.cast_unsigned()),
            &[0x00, 0x80],
        ),
        (
            Xcdr2Primitive::I16,
            u64::from(i16::MAX.cast_unsigned()),
            &[0xff, 0x7f],
        ),
        (Xcdr2Primitive::U16, 0x0201, &[0x01, 0x02]),
        (
            Xcdr2Primitive::I32,
            u64::from(i32::MIN.cast_unsigned()),
            &[0x00, 0x00, 0x00, 0x80],
        ),
        (Xcdr2Primitive::U32, 0x0403_0201, &[0x01, 0x02, 0x03, 0x04]),
        (
            Xcdr2Primitive::I64,
            i64::MIN.cast_unsigned(),
            &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
        ),
        (
            Xcdr2Primitive::U64,
            0x0807_0605_0403_0201,
            &[0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08],
        ),
        (Xcdr2Primitive::F32, 0x3f80_0102, &[0x02, 0x01, 0x80, 0x3f]),
        (
            Xcdr2Primitive::F64,
            0x3ff0_0102_0304_0506,
            &[0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0xf0, 0x3f],
        ),
        (Xcdr2Primitive::Boolean, 1, &[0x01]),
    ];
    for (kind, bits, expected_le) in raw_cases {
        let encoded = kind
            .encode_scalar(bits)
            .map_err(|_| "legal scalar refused")?;
        assert_eq!(encoded.as_bytes(), expected_le);
        assert_eq!(kind.decode_scalar(encoded.as_bytes()), Ok(bits));
    }

    let signed_limits: [(Xcdr2Primitive, usize, i64, i64); 4] = [
        (
            Xcdr2Primitive::I8,
            1,
            i64::from(i8::MIN),
            i64::from(i8::MAX),
        ),
        (
            Xcdr2Primitive::I16,
            2,
            i64::from(i16::MIN),
            i64::from(i16::MAX),
        ),
        (
            Xcdr2Primitive::I32,
            4,
            i64::from(i32::MIN),
            i64::from(i32::MAX),
        ),
        (Xcdr2Primitive::I64, 8, i64::MIN, i64::MAX),
    ];
    for (kind, width, min, max) in signed_limits {
        for value in [min, -1, 0, 1, max] {
            let encoded = kind
                .encode_signed(value)
                .map_err(|_| "signed limit refused")?;
            let expected = value.to_le_bytes();
            let expected_slice = expected.get(..width).ok_or("width")?;
            assert_eq!(encoded.as_bytes(), expected_slice);
            assert_eq!(kind.decode_signed(encoded.as_bytes()), Ok(value));
        }
        if let Some(below) = min.checked_sub(1) {
            assert_eq!(kind.encode_signed(below), Err(ScalarError::OutOfRange));
        }
        if let Some(above) = max.checked_add(1) {
            assert_eq!(kind.encode_signed(above), Err(ScalarError::OutOfRange));
        }
    }

    let unsigned_limits: [(Xcdr2Primitive, usize, u64); 4] = [
        (Xcdr2Primitive::U8, 1, u64::from(u8::MAX)),
        (Xcdr2Primitive::U16, 2, u64::from(u16::MAX)),
        (Xcdr2Primitive::U32, 4, u64::from(u32::MAX)),
        (Xcdr2Primitive::U64, 8, u64::MAX),
    ];
    for (kind, width, max) in unsigned_limits {
        for value in [0, 1, max] {
            let encoded = kind
                .encode_unsigned(value)
                .map_err(|_| "unsigned limit refused")?;
            let expected = value.to_le_bytes();
            let expected_slice = expected.get(..width).ok_or("width")?;
            assert_eq!(encoded.as_bytes(), expected_slice);
            assert_eq!(kind.decode_unsigned(encoded.as_bytes()), Ok(value));
        }
        if let Some(above) = max.checked_add(1) {
            assert_eq!(kind.encode_unsigned(above), Err(ScalarError::OutOfRange));
        }
    }
    Ok(())
}

#[test]
fn scalar_refuses_invalid_boolean_wrong_widths_and_truncation() -> Outcome {
    for bad_bool in [2u64, 3, 0x80, 0xff, u64::MAX] {
        assert_eq!(
            Xcdr2Primitive::Boolean.encode_scalar(bad_bool),
            Err(ScalarError::OutOfRange)
        );
    }
    for bad_octet in [2u8, 3, 0x80, 0xff] {
        assert_eq!(
            Xcdr2Primitive::Boolean.decode_scalar(&[bad_octet]),
            Err(ScalarError::OutOfRange)
        );
    }

    let oversized = [0u8; 9];
    for (kind, width, top, _) in ALL {
        let encoded = kind.encode_scalar(top).map_err(|_| "legal top refused")?;
        let full = encoded.as_bytes();
        // Every truncated prefix from 0 up to width - 1 is refused.
        for short_len in 0..width {
            let short = full.get(..short_len).ok_or("short")?;
            assert_eq!(kind.decode_scalar(short), Err(ScalarError::LengthMismatch));
        }
        // Every wider slice (including 9 bytes for 8-byte primitives) is refused.
        let longer_len = width.checked_add(1).ok_or("overflow")?;
        let too_long = oversized.get(..longer_len).ok_or("oversized")?;
        assert_eq!(
            kind.decode_scalar(too_long),
            Err(ScalarError::LengthMismatch)
        );
    }
    Ok(())
}
