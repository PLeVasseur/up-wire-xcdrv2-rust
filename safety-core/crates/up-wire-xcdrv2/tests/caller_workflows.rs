// SPDX-License-Identifier: Apache-2.0
//! Caller workflows: seven downstream callers, kept as a permanent regression suite. Public imports
//! only. The API contract is in `api_contract.rs`.
use std::collections::HashMap;
use up_wire_xcdrv2::{
    CodecBounds, DecodedBody, ScalarError, SetupError, Xcdr2Decoder, Xcdr2Error, Xcdr2Field,
    Xcdr2Primitive, Xcdr2Wire,
};

const LIMITS: CodecBounds = CodecBounds { max_size: 64 };

/// A declaration an ECU keeps in flash.
static STATUS: [Xcdr2Field<'static>; 3] = [
    Xcdr2Field {
        mandatory: true,
        ..Xcdr2Field::scalar(b"ready", Xcdr2Primitive::Boolean)
    },
    Xcdr2Field::scalar(b"torque", Xcdr2Primitive::I16),
    Xcdr2Field::array(b"wheel", Xcdr2Primitive::U16, &[2]),
];

/// 1. Normal use: write one record, then read each member from the bound body, every scalar at
///    its own width.
#[test]
fn normal_use() -> Result<(), Box<dyn core::error::Error>> {
    let wire = Xcdr2Wire::new(LIMITS, &STATUS)?;
    let ready = Xcdr2Primitive::Boolean.encode_scalar(1)?;
    let torque = Xcdr2Primitive::I16.encode_signed(-300)?;
    let mut out = [0; 64];
    let used = wire.encoder().encode_into(
        &[ready.as_bytes(), torque.as_bytes(), &[10, 0, 11, 0]],
        &mut out,
    )?;
    let (frame, _unused) = out.split_at(used);

    let body = wire.decoder().decode(frame)?;
    let torque = body.member(1).ok_or("torque is declared")?;
    assert_eq!(Xcdr2Primitive::I16.decode_signed(torque), Ok(-300));
    let wheels: Vec<_> = body
        .member(2)
        .ok_or("wheel is declared")?
        .chunks(2)
        .map(|octets| Xcdr2Primitive::U16.decode_unsigned(octets))
        .collect();
    assert_eq!(wheels, [Ok(10), Ok(11)]);
    Ok(())
}

/// 2. Refusal: the error names the member or the repair, the buffer is as it was, and the retry
///    works.
#[test]
fn refusal_then_retry() -> Result<(), SetupError> {
    let encoder = Xcdr2Wire::new(LIMITS, &STATUS)?.encoder();
    let mut out = [0xA5; 20];
    assert_eq!(
        encoder.encode_into(&[&[1], &[0; 4], &[0; 4]], &mut out),
        Err(Xcdr2Error::InvalidValue { index: 1 })
    );
    let good: [&[u8]; 3] = [&[1], &[0; 2], &[0; 4]];
    let (small, _rest) = out.split_at_mut(15);
    assert_eq!(
        encoder.encode_into(&good, small),
        Err(Xcdr2Error::OutputTooSmall)
    );
    assert_eq!(out, [0xA5; 20]);
    assert_eq!(encoder.encode_into(&good, &mut out), Ok(16));
    Ok(())
}

/// 3. Other deployments: the caller chooses the bound and the member count, including none.
#[test]
fn other_bounds_and_member_counts() -> Result<(), Box<dyn core::error::Error>> {
    assert_eq!(
        Xcdr2Wire::new(CodecBounds { max_size: 15 }, &STATUS),
        Err(SetupError::ExceedsBound)
    );
    assert!(Xcdr2Wire::new(CodecBounds { max_size: 16 }, &STATUS).is_ok());
    assert!(Xcdr2Wire::new(CodecBounds { max_size: 7 }, &[]).is_err());

    let empty = Xcdr2Wire::new(CodecBounds { max_size: 8 }, &[])?;
    let mut out = [0xA5; 8];
    assert_eq!(empty.encoder().encode_into(&[], &mut out), Ok(8));
    let body = empty.decoder().decode(&out)?;
    assert_eq!(body.members().next(), None);
    Ok(())
}

/// 4. A missing member is `None`. This wire has no absent payload and no empty member, because
///    every dimension is positive, so an empty default is refused rather than read as absent.
#[test]
fn absent_is_not_empty() -> Result<(), Box<dyn core::error::Error>> {
    let mut field = Xcdr2Field::from(("mode", Xcdr2Primitive::U8));
    assert!(Xcdr2Wire::new(LIMITS, &[field]).is_ok());
    field.default_bits = Some(&[]);
    assert_eq!(
        Xcdr2Wire::new(LIMITS, &[field]),
        Err(SetupError::InvalidDefault)
    );

    let wire = Xcdr2Wire::new(LIMITS, &STATUS)?;
    let mut out = [0; 16];
    wire.encoder()
        .encode_into(&[&[0], &[0; 2], &[0; 4]], &mut out)?;
    let body = wire.decoder().decode(&out)?;
    assert_eq!(body.member(0), Some(&[0][..]));
    assert_eq!(body.member(3), None);
    Ok(())
}

/// 5. Downstream composition: `?` into another error type, a map keyed by primitive, and views
///    returned from a helper without the frame.
#[test]
fn downstream_composition() -> Result<(), Box<dyn core::error::Error>> {
    fn receive<'a, 'b>(
        decoder: &Xcdr2Decoder<'a>,
        frame: &'b [u8],
    ) -> Result<DecodedBody<'a, 'b>, Box<dyn core::error::Error>> {
        Ok(decoder.decode(frame)?)
    }
    let wire = Xcdr2Wire::new(LIMITS, &STATUS)?;
    let mut out = [0; 16];
    wire.encoder()
        .encode_into(&[&[1], &[2, 0], &[3, 0, 4, 0]], &mut out)?;

    // The members outlive the decoder and the body view. They borrow the frame alone.
    let by_kind: HashMap<Xcdr2Primitive, &[u8]> = {
        let body = receive(&wire.decoder(), &out)?;
        wire.fields()
            .iter()
            .map(|field| field.kind)
            .zip(body.members())
            .collect()
    };
    assert_eq!(by_kind.get(&Xcdr2Primitive::I16), Some(&&[2, 0][..]));

    let refused = receive(&wire.decoder(), &out[..7]);
    assert!(refused.is_err_and(|error| error.to_string().contains("header")));
    Ok(())
}

/// 6. End-to-end scalar round-trip across all eleven primitive kinds through both the scalar API
///    and a full `Xcdr2Wire` frame: integer limits, signed zero (`-0.0`/`+0.0`), NaN payload bits
///    and asymmetric little-endian patterns survive unchanged.
#[test]
fn scalar_roundtrip_all_eleven_kinds_signed_zero_nan_and_limits(
) -> Result<(), Box<dyn core::error::Error>> {
    const ALL_ELEVEN: [Xcdr2Field<'static>; 11] = [
        Xcdr2Field::scalar(b"i8", Xcdr2Primitive::I8),
        Xcdr2Field::scalar(b"u8", Xcdr2Primitive::U8),
        Xcdr2Field::scalar(b"i16", Xcdr2Primitive::I16),
        Xcdr2Field::scalar(b"u16", Xcdr2Primitive::U16),
        Xcdr2Field::scalar(b"i32", Xcdr2Primitive::I32),
        Xcdr2Field::scalar(b"u32", Xcdr2Primitive::U32),
        Xcdr2Field::scalar(b"i64", Xcdr2Primitive::I64),
        Xcdr2Field::scalar(b"u64", Xcdr2Primitive::U64),
        Xcdr2Field::scalar(b"f32", Xcdr2Primitive::F32),
        Xcdr2Field::scalar(b"f64", Xcdr2Primitive::F64),
        Xcdr2Field::scalar(b"flag", Xcdr2Primitive::Boolean),
    ];

    let wire = Xcdr2Wire::new(CodecBounds { max_size: 128 }, &ALL_ELEVEN)?;

    let passes: [([u64; 11], &str); 3] = [
        (
            [
                u64::from(i8::MIN as u8),
                u64::from(u8::MIN),
                u64::from(i16::MIN as u16),
                u64::from(u16::MIN),
                u64::from(i32::MIN as u32),
                u64::from(u32::MIN),
                i64::MIN as u64,
                u64::MIN,
                u64::from((-0.0_f32).to_bits()),
                (-0.0_f64).to_bits(),
                0,
            ],
            "minimums and negative zero",
        ),
        (
            [
                u64::from(i8::MAX as u8),
                u64::from(u8::MAX),
                u64::from(i16::MAX as u16),
                u64::from(u16::MAX),
                u64::from(i32::MAX as u32),
                u64::from(u32::MAX),
                i64::MAX as u64,
                u64::MAX,
                u64::from(0.0_f32.to_bits()),
                0.0_f64.to_bits(),
                1,
            ],
            "maximums and positive zero",
        ),
        (
            [
                u64::from((-0x55_i8) as u8),
                0xa5,
                u64::from((-0x1234_i16) as u16),
                0x0201,
                u64::from((-0x0102_0304_i32) as u32),
                0x0403_0201,
                (-0x0102_0304_0506_0708_i64) as u64,
                0x0807_0605_0403_0201,
                u64::from(0x7fc0_1234_u32),
                0x7ff8_0012_3456_789a,
                1,
            ],
            "asymmetric little-endian and NaN payloads",
        ),
    ];

    for (bits_set, label) in passes {
        let mut scalars = Vec::with_capacity(ALL_ELEVEN.len());
        for (field, bits) in ALL_ELEVEN.iter().zip(bits_set) {
            let encoded = field.kind.encode_scalar(bits)?;
            let width = usize::try_from(field.kind.width())?;
            let le = bits.to_le_bytes();
            let expected = le.get(..width).ok_or("width within u64")?;
            assert_eq!(encoded.as_bytes(), expected, "{label}: {field:?}");
            assert_eq!(
                field.kind.decode_scalar(encoded.as_bytes()),
                Ok(bits),
                "{label}: direct scalar decode"
            );
            scalars.push(encoded);
        }

        let views: Vec<&[u8]> = scalars.iter().map(|s| s.as_bytes()).collect();
        let mut buf = [0u8; 128];
        let used = wire.encoder().encode_into(&views, &mut buf)?;
        let (frame, _rest) = buf.split_at(used);
        let body = wire.decoder().decode(frame)?;

        for (index, (field, expected_bits)) in ALL_ELEVEN.iter().zip(bits_set).enumerate() {
            let member = body.member(index).ok_or("member present")?;
            assert_eq!(
                field.kind.decode_scalar(member),
                Ok(expected_bits),
                "{label}: wire member {index}"
            );
        }
    }

    // Signed zero wire representations stay distinct on the wire for both F32 and F64.
    let f32_neg = Xcdr2Primitive::F32.encode_scalar(u64::from((-0.0_f32).to_bits()))?;
    let f32_pos = Xcdr2Primitive::F32.encode_scalar(u64::from(0.0_f32.to_bits()))?;
    assert_eq!(f32_neg.as_bytes(), [0x00, 0x00, 0x00, 0x80]);
    assert_eq!(f32_pos.as_bytes(), [0x00, 0x00, 0x00, 0x00]);
    assert_ne!(f32_neg, f32_pos);

    let f64_neg = Xcdr2Primitive::F64.encode_scalar((-0.0_f64).to_bits())?;
    let f64_pos = Xcdr2Primitive::F64.encode_scalar(0.0_f64.to_bits())?;
    assert_eq!(
        f64_neg.as_bytes(),
        [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80]
    );
    assert_eq!(
        f64_pos.as_bytes(),
        [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    );
    assert_ne!(f64_neg, f64_pos);

    // Signaling and negative NaN payloads survive bit-for-bit without canonicalization.
    for nan32 in [0x7f80_0001_u32, 0xff80_5a5a_u32, 0xffc0_cafe_u32] {
        let encoded = Xcdr2Primitive::F32.encode_scalar(u64::from(nan32))?;
        assert_eq!(encoded.as_bytes(), nan32.to_le_bytes());
        assert_eq!(
            Xcdr2Primitive::F32.decode_scalar(encoded.as_bytes()),
            Ok(u64::from(nan32))
        );
    }
    for nan64 in [
        0x7ff0_0000_0000_0001_u64,
        0xfff0_0000_0000_a55a_u64,
        0xfff8_fedc_ba98_7654_u64,
    ] {
        let encoded = Xcdr2Primitive::F64.encode_scalar(nan64)?;
        assert_eq!(encoded.as_bytes(), nan64.to_le_bytes());
        assert_eq!(
            Xcdr2Primitive::F64.decode_scalar(encoded.as_bytes()),
            Ok(nan64)
        );
    }

    // Signed and unsigned integer endpoint round-trips through typed helpers.
    for (kind, min, max) in [
        (Xcdr2Primitive::I8, i64::from(i8::MIN), i64::from(i8::MAX)),
        (
            Xcdr2Primitive::I16,
            i64::from(i16::MIN),
            i64::from(i16::MAX),
        ),
        (
            Xcdr2Primitive::I32,
            i64::from(i32::MIN),
            i64::from(i32::MAX),
        ),
        (Xcdr2Primitive::I64, i64::MIN, i64::MAX),
    ] {
        for value in [min, max] {
            let encoded = kind.encode_signed(value)?;
            assert_eq!(kind.decode_signed(encoded.as_bytes()), Ok(value));
        }
    }
    for (kind, max) in [
        (Xcdr2Primitive::U8, u64::from(u8::MAX)),
        (Xcdr2Primitive::U16, u64::from(u16::MAX)),
        (Xcdr2Primitive::U32, u64::from(u32::MAX)),
        (Xcdr2Primitive::U64, u64::MAX),
    ] {
        for value in [0, max] {
            let encoded = kind.encode_unsigned(value)?;
            assert_eq!(kind.decode_unsigned(encoded.as_bytes()), Ok(value));
        }
    }
    Ok(())
}

/// 7. Refusals through the public scalar and wire APIs: Boolean `2`, wrong widths, and truncated
///    scalar and frame inputs.
#[test]
fn scalar_and_wire_refuse_bad_boolean_wrong_widths_and_truncation(
) -> Result<(), Box<dyn core::error::Error>> {
    // Boolean 2 refused at every layer.
    assert_eq!(
        Xcdr2Primitive::Boolean.encode_scalar(2),
        Err(ScalarError::OutOfRange)
    );
    assert_eq!(
        Xcdr2Primitive::Boolean.decode_scalar(&[2]),
        Err(ScalarError::OutOfRange)
    );

    let wire = Xcdr2Wire::new(LIMITS, &STATUS)?;
    let mut out = [0xA5; 32];
    assert_eq!(
        wire.encoder()
            .encode_into(&[&[2], &[0, 0], &[0, 0, 0, 0]], &mut out),
        Err(Xcdr2Error::InvalidValue { index: 0 })
    );
    assert_eq!(out, [0xA5; 32]);

    let valid_len = wire
        .encoder()
        .encode_into(&[&[1], &[0x34, 0x12], &[1, 0, 2, 0]], &mut out)?;
    // Corrupt the Boolean octet in the framed body to 2 -> InvalidBoolean.
    let mut bad_bool_frame = [0u8; 32];
    bad_bool_frame.copy_from_slice(&out);
    if let Some(slot) = bad_bool_frame.get_mut(8) {
        *slot = 2;
    }
    assert_eq!(
        wire.decoder()
            .decode(bad_bool_frame.get(..valid_len).ok_or("frame slice")?),
        Err(Xcdr2Error::InvalidBoolean)
    );

    // Every truncated frame prefix is refused: < 8 -> Truncated, 8..valid_len -> LengthMismatch.
    for cut in 0..valid_len {
        let prefix = out.get(..cut).ok_or("prefix")?;
        let expected = if cut < 8 {
            Xcdr2Error::Truncated
        } else {
            Xcdr2Error::LengthMismatch
        };
        assert_eq!(wire.decoder().decode(prefix), Err(expected));
    }

    // Wrong widths and truncated slices across all eleven primitives.
    let nine = [0u8; 9];
    for kind in [
        Xcdr2Primitive::I8,
        Xcdr2Primitive::U8,
        Xcdr2Primitive::I16,
        Xcdr2Primitive::U16,
        Xcdr2Primitive::I32,
        Xcdr2Primitive::U32,
        Xcdr2Primitive::I64,
        Xcdr2Primitive::U64,
        Xcdr2Primitive::F32,
        Xcdr2Primitive::F64,
        Xcdr2Primitive::Boolean,
    ] {
        let width = usize::try_from(kind.width())?;
        for short_len in 0..width {
            let short = nine.get(..short_len).ok_or("short")?;
            assert_eq!(kind.decode_scalar(short), Err(ScalarError::LengthMismatch));
        }
        let wide_len = width.checked_add(1).ok_or("width + 1")?;
        let wide = nine.get(..wide_len).ok_or("wide")?;
        assert_eq!(kind.decode_scalar(wide), Err(ScalarError::LengthMismatch));
    }
    Ok(())
}
