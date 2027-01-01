// SPDX-License-Identifier: Apache-2.0
//! Little-endian octets of one element, at the element's own width.
//!
//! Corresponds to `writeLE`, `readLE` and the legality of a `Scalar` in
//! `UPProtocol.Wires.XCDR2`.

use crate::primitive::Xcdr2Primitive;

/// Why a scalar was refused.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum ScalarError {
    /// The primitive is not of the family the call converts, for example `encode_signed` on
    /// `U16`.
    KindMismatch,
    /// The value does not fit the primitive, or a Boolean is neither 0 nor 1.
    OutOfRange,
    /// The octet count is not the primitive's width.
    LengthMismatch,
}

#[cfg(not(charon))]
impl core::fmt::Display for ScalarError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::KindMismatch => "primitive is not of the requested scalar family",
            Self::OutOfRange => "value is not legal for the primitive",
            Self::LengthMismatch => "octet count differs from the primitive's width",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for ScalarError {}

/// The octets of one encoded element, exactly as many as its primitive is wide.
///
/// The encoding functions of [`Xcdr2Primitive`] are the only way to build one:
///
/// ```compile_fail,E0451
/// let forged = up_wire_xcdrv2::EncodedScalar { octets: [0; 8], width: 9 };
/// ```
// Comparing arrays would add an external axiom to the proof model, and only callers compare
// scalars, so equality is compiled out for Charon.
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct EncodedScalar {
    /// The element, low-order octet first, then zeros.
    octets: [u8; 8],
    /// Octets in use: 1, 2, 4 or 8.
    width: u8,
}

impl EncodedScalar {
    /// The element's octets, low-order octet first.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        match self.octets.get(..usize::from(self.width)) {
            Some(octets) => octets,
            // Unreachable: `encode_scalar` sets a width of at most eight.
            None => &[],
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for EncodedScalar {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("EncodedScalar")
            .field(&self.as_bytes())
            .finish()
    }
}

/// Element conversions. The raw functions take every primitive as its bit pattern. The signed
/// and unsigned functions take numeric values and refuse primitives of another family, so a
/// negative number can never be mistaken for a wide bit pattern.
impl Xcdr2Primitive {
    /// Encodes the bit pattern of one element (`writeLE (width k)`).
    ///
    /// Pass a floating-point value as its `to_bits()` and a Boolean as 0 or 1. For integers
    /// prefer [`encode_signed`](Self::encode_signed) and
    /// [`encode_unsigned`](Self::encode_unsigned): `-1_i16 as u64` sign-extends to 64 bits and
    /// is refused here.
    ///
    /// ```
    /// use up_wire_xcdrv2::Xcdr2Primitive;
    /// let half = Xcdr2Primitive::F32.encode_scalar(u64::from(0.5_f32.to_bits()))?;
    /// assert_eq!(half.as_bytes(), 0.5_f32.to_le_bytes());
    /// # Ok::<(), up_wire_xcdrv2::ScalarError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`ScalarError::OutOfRange`] when [`admits`](Self::admits) refuses `bits`.
    pub const fn encode_scalar(self, bits: u64) -> Result<EncodedScalar, ScalarError> {
        if self.admits(bits) {
            Ok(EncodedScalar {
                octets: bits.to_le_bytes(),
                width: self.byte_width(),
            })
        } else {
            Err(ScalarError::OutOfRange)
        }
    }

    /// Reads the bit pattern of one element (`readLE`).
    ///
    /// # Errors
    ///
    /// [`ScalarError::LengthMismatch`] when `octets` is not exactly one element, then
    /// [`ScalarError::OutOfRange`] for a Boolean octet other than 0 and 1.
    pub fn decode_scalar(self, octets: &[u8]) -> Result<u64, ScalarError> {
        if octets.len() != usize::from(self.byte_width()) {
            return Err(ScalarError::LengthMismatch);
        }
        let mut value: u64 = 0;
        let mut index = octets.len();
        // Fold from the most significant octet: `value` holds the suffix from `index`.
        while index > 0 {
            // Cannot wrap: `index > 0`.
            index = index.wrapping_sub(1);
            match octets.get(index) {
                Some(octet) => value = (value << 8) | u64::from(*octet),
                None => return Err(ScalarError::LengthMismatch),
            }
        }
        if self.admits(value) {
            Ok(value)
        } else {
            Err(ScalarError::OutOfRange)
        }
    }

    /// Encodes a signed integer in two's complement.
    ///
    /// ```
    /// use up_wire_xcdrv2::{ScalarError, Xcdr2Primitive};
    /// let element = Xcdr2Primitive::I16.encode_signed(-2)?;
    /// assert_eq!(element.as_bytes(), [0xfe, 0xff]);
    /// assert_eq!(Xcdr2Primitive::I16.decode_signed(element.as_bytes()), Ok(-2));
    /// assert_eq!(Xcdr2Primitive::I8.encode_signed(128), Err(ScalarError::OutOfRange));
    /// # Ok::<(), ScalarError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`ScalarError::KindMismatch`] unless the primitive is `I8`, `I16`, `I32` or `I64`, then
    /// [`ScalarError::OutOfRange`] when `value` does not fit its width.
    pub const fn encode_signed(self, value: i64) -> Result<EncodedScalar, ScalarError> {
        if !self.is_signed() {
            return Err(ScalarError::KindMismatch);
        }
        let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_le_bytes();
        let (in_range, bits) = match self.byte_width() {
            1 => (
                value >= -128 && value <= 127,
                u64::from_le_bytes([b0, 0, 0, 0, 0, 0, 0, 0]),
            ),
            2 => (
                value >= -32_768 && value <= 32_767,
                u64::from_le_bytes([b0, b1, 0, 0, 0, 0, 0, 0]),
            ),
            4 => (
                value >= -2_147_483_648 && value <= 2_147_483_647,
                u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0]),
            ),
            _ => (true, u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])),
        };
        if !in_range {
            return Err(ScalarError::OutOfRange);
        }
        self.encode_scalar(bits)
    }

    /// Reads a two's-complement signed integer and sign-extends it.
    ///
    /// # Errors
    ///
    /// [`ScalarError::KindMismatch`] unless the primitive is `I8`, `I16`, `I32` or `I64`, then
    /// [`ScalarError::LengthMismatch`] when `octets` is not exactly one element.
    pub fn decode_signed(self, octets: &[u8]) -> Result<i64, ScalarError> {
        if !self.is_signed() {
            return Err(ScalarError::KindMismatch);
        }
        let bits = match self.decode_scalar(octets) {
            Ok(bits) => bits,
            Err(error) => return Err(error),
        };
        let [b0, b1, b2, b3, b4, b5, b6, b7] = bits.to_le_bytes();
        Ok(match self.byte_width() {
            1 => i64::from(i8::from_le_bytes([b0])),
            2 => i64::from(i16::from_le_bytes([b0, b1])),
            4 => i64::from(i32::from_le_bytes([b0, b1, b2, b3])),
            _ => i64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]),
        })
    }

    /// Encodes an unsigned integer.
    ///
    /// # Errors
    ///
    /// [`ScalarError::KindMismatch`] unless the primitive is `U8`, `U16`, `U32` or `U64`, then
    /// [`ScalarError::OutOfRange`] when `value` does not fit its width.
    pub const fn encode_unsigned(self, value: u64) -> Result<EncodedScalar, ScalarError> {
        if self.is_unsigned() {
            self.encode_scalar(value)
        } else {
            Err(ScalarError::KindMismatch)
        }
    }

    /// Reads an unsigned integer.
    ///
    /// # Errors
    ///
    /// [`ScalarError::KindMismatch`] unless the primitive is `U8`, `U16`, `U32` or `U64`, then
    /// [`ScalarError::LengthMismatch`] when `octets` is not exactly one element.
    pub fn decode_unsigned(self, octets: &[u8]) -> Result<u64, ScalarError> {
        if self.is_unsigned() {
            self.decode_scalar(octets)
        } else {
            Err(ScalarError::KindMismatch)
        }
    }

    /// Whether this is one of the four signed integers.
    const fn is_signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    /// Whether this is one of the four unsigned integers.
    const fn is_unsigned(self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64)
    }
}
