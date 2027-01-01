// SPDX-License-Identifier: Apache-2.0
//! `up-elf-check` probe for up-wire-xcdrv2: opaque inputs keep the operations called here in
//! the linked image, where the zero-trap, zero-panic and stack audits see them.
//!
//! Called: every public function and inherent method that runs on the target, `From<(&str, _)>`
//! for `Xcdr2Field`, `up_core::WireCodec` on `Xcdr2Codec` composed with `encode_framed` and
//! `decode_framed`, every derived `Clone`, and `PartialEq` of the error types, `CodecBounds`,
//! `SizeClass`, `Xcdr2Primitive`, `Xcdr2Encoded` and `Xcdr2BodyBuf`.
//!
//! Not called, so without a stack figure: the `Iterator` impls of `MemberViews` (`next_member` and
//! `remaining` are called), the cold `Debug`, `Display` and `Error` impls, `Hash`, and `PartialEq`
//! of the other types. The trap and panic audit of the crate object still covers any of their code
//! that the crate itself emits. `Xcdr2Field::scalar` and `Xcdr2Field::array` run only at compile
//! time, in the statics below.
//!
//! Inputs pass through `black_box`; results are observed as scalars or through an inlined XOR
//! fold over bytes, never by escaping a whole aggregate.

use core::hint::black_box;
use up_core::wire::{decode_framed, encode_framed, NoEnvelope, WireCodec};
use up_core::WireFormatId;
use up_wire_xcdrv2::{
    padding, CodecBounds, EncodedScalar, ScalarError, SetupError, SizeClass, Xcdr2BodyBuf,
    Xcdr2Codec, Xcdr2Encoded, Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
    XCDR2_FORMAT_ID_MIN,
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
    black_box(e.to_status_code().raw_code());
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
    let from_str = Xcdr2Field::from((black_box("flag"), black_box(Xcdr2Primitive::Boolean)));
    black_box(from_str.size());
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
            black_box(members.remaining());
            while let Some(m) = members.next_member() {
                black_box(fold(m));
            }
            black_box(members.remaining());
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

#[inline(never)]
fn probe_wire_codec() {
    let fields = black_box(&FIELDS[..]);
    let limits = CodecBounds {
        max_size: black_box(64),
    };
    let wire = match Xcdr2Wire::new(limits, fields) {
        Ok(w) => w,
        Err(e) => {
            see_setup(e);
            return;
        }
    };
    let codec = match Xcdr2Codec::<32>::new(wire, WireFormatId(black_box(XCDR2_FORMAT_ID_MIN))) {
        Ok(c) => c.clone(),
        Err(code) => {
            black_box(code.raw_code());
            return;
        }
    };
    black_box(codec.wire().size_class().extent());
    black_box(codec.format().0);
    black_box(codec.wire_format().0);
    let values: [&[u8]; 3] = [&VALUE0, &VALUE1, &VALUE2];
    let mut msg = Xcdr2BodyBuf::<32>::default();
    black_box(msg.is_empty());
    if let Err(e) = codec.pack(black_box(&values[..]), &mut msg) {
        see_codec(e);
        return;
    }
    black_box(msg.len());
    black_box(fold(msg.as_bytes()));
    let mut out = [0u8; 40];
    let written = match encode_framed(&codec, &NoEnvelope, &msg, &mut out) {
        Ok(n) => n,
        Err(code) => {
            black_box(code.raw_code());
            return;
        }
    };
    black_box(written);
    let mut decoded = Xcdr2BodyBuf::<32>::new();
    let frame = black_box(&out[..]);
    if let Some(used) = frame.get(..black_box(written)) {
        match decode_framed(&codec, &NoEnvelope, used, &mut decoded) {
            Ok(()) => {
                black_box(decoded == msg);
                let dup = decoded.clone();
                black_box(dup == decoded);
                if let Ok(body) = codec.view(&decoded) {
                    black_box(fold(body.as_bytes()));
                }
            }
            Err(code) => {
                black_box(code.raw_code());
            }
        }
    }
    decoded.clear();
    black_box(decoded.is_empty());
}

/// Probe entry point called by the harness-generated root.
pub fn up_audit_entry() {
    probe_primitive();
    probe_scalar();
    probe_codec();
    probe_wire_codec();
}
