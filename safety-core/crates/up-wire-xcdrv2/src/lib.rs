// SPDX-License-Identifier: Apache-2.0
//! Allocation-free appendable little-endian XCDR2 codec core.
//!
//! Declare the members once, accept the declaration as an [`Xcdr2Wire`], then encode into a
//! caller-supplied buffer and read members back from a view bound to the received frame:
//!
//! ```
//! use up_wire_xcdrv2::{CodecBounds, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};
//!
//! const FIELDS: [Xcdr2Field<'static>; 2] = [
//!     Xcdr2Field::scalar(b"gear", Xcdr2Primitive::I8),
//!     Xcdr2Field::array(b"wheel_speed", Xcdr2Primitive::U16, &[4]),
//! ];
//! let wire = Xcdr2Wire::new(CodecBounds { max_size: 64 }, &FIELDS)?;
//!
//! let gear = Xcdr2Primitive::I8.encode_signed(-1)?;
//! let mut out = [0; 64];
//! let used = wire
//!     .encoder()
//!     .encode_into(&[gear.as_bytes(), &[1, 0, 2, 0, 3, 0, 4, 0]], &mut out)?;
//!
//! let body = wire.decoder().decode(&out[..used])?;
//! let gear = body.member(0).ok_or("no such member")?;
//! assert_eq!(Xcdr2Primitive::I8.decode_signed(gear), Ok(-1));
//! assert_eq!(body.member(1), Some(&[1, 0, 2, 0, 3, 0, 4, 0][..]));
//! assert_eq!(body.member(2), None);
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
//!
//! Every walk over the members is a loop bounded by the member count, so stack use does not
//! depend on the declaration or on the input.

#![no_std]
#![forbid(unsafe_code)]
// The `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

#[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
compile_error!("up-wire-xcdrv2 supports only 32-bit and 64-bit pointer widths");

mod bounds;
mod codec;
mod primitive;
mod scalar;
mod walk;

pub use bounds::{CodecBounds, SetupError, SizeClass};
pub use codec::{
    DecodedBody, MemberViews, Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Decoder, Xcdr2Encoder, Xcdr2Error,
    Xcdr2Wire, XCDR2_FORMAT_ID_MAX, XCDR2_FORMAT_ID_MIN,
};
pub use primitive::{padding, Xcdr2Encoded, Xcdr2Field, Xcdr2Primitive};
pub use scalar::{EncodedScalar, ScalarError};

#[cfg(test)]
mod tests;
