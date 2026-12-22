// SPDX-License-Identifier: Apache-2.0
//! check-target-elf probe for up-wire-xcdrv2 C2: opaque inputs keep the operations called here in
//! the linked image, where the zero-trap, zero-panic and stack audits see them.
//!
//! Called: every public function and inherent method that runs on the target, every derived
//! `Clone`, and `PartialEq` of the error types, `CodecBounds`, `SizeClass`, `Xcdr2Primitive` and
//! `Xcdr2Encoded`.
//!
//! Not called, so without a stack figure: the `Iterator` impls of `MemberViews` (`next_member` is
//! called), `From<(&str, _)>` for `Xcdr2Field`, the cold `Debug`, `Display` and `Error` impls,
//! `Hash`, and `PartialEq` of the other types. The trap and panic audit of the crate object still
//! covers any of their code that the crate itself emits. `Xcdr2Field::scalar` and
//! `Xcdr2Field::array` run only at compile time, in the statics below.
//!
//! Inputs pass through `black_box`; results are observed as scalars or through an inlined XOR
//! fold over bytes, never by escaping a whole aggregate.

use core::hint::black_box;
use up_wire_xcdrv2::{
    padding, CodecBounds, EncodedScalar, ScalarError, SetupError, SizeClass, Xcdr2Encoded,
    Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
};

static DIMS: [u32; 2] = [2, 3];
static DEFAULT: [u8; 2] = [1, 0];
static FIELDS: [Xcdr2Field<'static>; 3] = [
    Xcdr2Field {
        mandatory: true,
        ..Xcdr2Field::scalar(b"flag", Xcdr2Primitive::Boolean)
    },
    Xcdr2Field::array(b"word", Xcdr2Primitive::U32, &DIMS),
    Xcdr2Field {
        default_bits: Some(&DEFAULT),
        ..Xcdr2Field::array(b"pair", Xcdr2Primitive::U8, &[2])
    },
];
static VALUE0: [u8; 1] = [1];
static VALUE1: [u8; 24] = [7; 24];
static VALUE2: [u8; 2] = [3, 4];

#[inline(always)]
fn fold(bytes: &[u8]) -> u8 {
    let mut acc = 0u8;
    for b in bytes {
        acc ^= *b;
    }
    acc
}

#[inline(always)]
fn see_setup(e: SetupError) {
    black_box(match e {
        SetupError::TooManyFields => 1u8,
        SetupError::EmptyDimension => 2,
        SetupError::InvalidDefault => 3,
        SetupError::BodyTooLarge => 4,
        SetupError::ExceedsBound => 5,
        SetupError::DuplicateName => 6,
    });
}

#[inline(always)]
fn see_codec(e: Xcdr2Error) {
    if let Xcdr2Error::InvalidValue { index } = e {
        black_box(index);
    }
    black_box(e == black_box(Xcdr2Error::Misaligned));
}

#[inline(always)]
fn see_element(r: Result<EncodedScalar, ScalarError>) {
    match r {
        Ok(e) => black_box(fold(e.clone().as_bytes())),
        Err(e) => black_box((e.clone() == ScalarError::OutOfRange) as u8),
    };
}

#[inline(always)]
fn see_value(r: Result<u64, ScalarError>) {
    match r {
        Ok(v) => black_box(v),
        Err(e) => black_box((e == ScalarError::LengthMismatch) as u64),
    };
}

#[inline(never)]
fn probe_scalar() {
    let k = black_box(Xcdr2Primitive::I16);
    let octets = black_box(&[1u8, 2][..]);
    see_element(k.encode_scalar(black_box(0x0201)));
    see_value(k.decode_scalar(octets));
    see_element(k.encode_signed(black_box(-2)));
    see_value(k.decode_signed(octets).map(|v| v as u64));
    see_element(k.encode_unsigned(black_box(2)));
    see_value(k.decode_unsigned(octets));
}

#[inline(never)]
fn probe_primitive() {
    let k = black_box(Xcdr2Primitive::U16);
    let other = black_box(Xcdr2Primitive::Boolean);
    black_box(k.width());
    black_box(k.gap(black_box(5)));
    black_box(k.admits(black_box(0x1_0000)));
    black_box(k == other);
    black_box(k.clone() == k);
    black_box(padding(black_box(13)));
    let f = black_box(&FIELDS)[1];
    let g = f.clone();
    black_box(g.size());
    black_box(f.admits(black_box(&VALUE1[..])));
    match Xcdr2Encoded::new(black_box(26)) {
        Some(e) => {
            black_box(fold(&e.header()));
            black_box(e.body_length());
            black_box(e.padding());
            black_box(e.length());
            black_box(e.clone() == e);
        }
        None => {
            black_box(0u8);
        }
    }
}

#[inline(never)]
fn probe_codec() {
    let fields = black_box(&FIELDS[..]);
    let limits = CodecBounds {
        max_size: black_box(64),
    };
    black_box(limits.clone() == limits);
    match SizeClass::new(limits, fields) {
        Ok(c) => {
            black_box(c.body_length());
            black_box(c.extent());
            black_box(c.clone() == c);
        }
        Err(e) => {
            black_box(e.clone() == e);
            see_setup(e);
        }
    }
    let wire = match Xcdr2Wire::new(limits, fields) {
        Ok(w) => w,
        Err(e) => {
            see_setup(e);
            return;
        }
    };
    let wire = wire.clone();
    black_box(wire.fields().len());
    black_box(wire.size_class().extent());
    let values: [&[u8]; 3] = [&VALUE0, &VALUE1, &VALUE2];
    let mut out = [0u8; 40];
    let encoder = wire.encoder().clone();
    match encoder.encode_into(black_box(&values[..]), &mut out) {
        Ok(used) => {
            black_box(used);
        }
        Err(e) => {
            black_box(e.clone() == e);
            see_codec(e);
        }
    }
    let frame = black_box(&out[..]);
    let decoder = wire.decoder().clone();
    let Some(frame) = frame.get(..black_box(36)) else {
        return;
    };
    match decoder.decode(frame) {
        Ok(body) => {
            let body = body.clone();
            black_box(fold(body.as_bytes()));
            let mut members = body.members();
            while let Some(m) = members.next_member() {
                black_box(fold(m));
            }
            match body.member(black_box(2)) {
                Some(m) => {
                    black_box(fold(m));
                }
                None => {
                    black_box(0u8);
                }
            }
        }
        Err(e) => see_codec(e),
    }
}

/// Probe entry point called by the harness-generated root.
pub fn uvh_audit_entry() {
    probe_primitive();
    probe_scalar();
    probe_codec();
}
