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
        assert_eq!(kind.width(), width as u64);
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
    for (position, (two, four)) in [0u64, 1, 0, 1]
        .iter()
        .zip(quad)
        .cycle()
        .take(16)
        .enumerate()
    {
        let position = position as u64;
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
    let refused: [(&[u8], Xcdr2Error); 6] = [
        (truncated, Xcdr2Error::Truncated),
        (
            &[1, 9, 0, 1, 3, 0, 0, 0, 0, 0, 1, 0],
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
            &[0, 9, 0, 1, 3, 0, 0, 0, 0, 0, 2, 0],
            Xcdr2Error::InvalidBoolean,
        ),
    ];
    for (frame, expected) in refused {
        assert_eq!(decoder.decode(frame), Err(expected));
    }
    // Option bits other than the low two of octet three are ignored.
    let options = [0u8, 9, 0xfc, 0x05, 3, 0, 0, 0, 0, 0, 1, 0];
    let body = decoder.decode(&options).map_err(|_| "refused")?;
    assert_eq!(body.as_bytes(), [0, 0, 1]);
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
