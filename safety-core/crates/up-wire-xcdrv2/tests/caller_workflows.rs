// SPDX-License-Identifier: Apache-2.0
//! Caller workflows: five downstream callers, kept as a permanent regression suite. Public imports
//! only. The API contract is in `api_contract.rs`.
use std::collections::HashMap;
use up_wire_xcdrv2::{
    CodecBounds, DecodedBody, SetupError, Xcdr2Decoder, Xcdr2Error, Xcdr2Field, Xcdr2Primitive,
    Xcdr2Wire,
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
