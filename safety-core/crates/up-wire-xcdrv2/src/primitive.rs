// SPDX-License-Identifier: Apache-2.0
//! Fixed-width XCDR2 primitives, field extents and the frame header.
//!
//! Corresponds to `Primitive`, `width`, `Field`, `size`, `gap`, `padding`, `validBits` and the
//! header part of `frame` in `UPProtocol.Wires.XCDR2`.

/// Every DHEADER value, field size and body length stays strictly below 2^32.
pub(crate) const LENGTH_LIMIT: u64 = 0x1_0000_0000;

/// Widens a `usize` to `u64`. Exact because `lib.rs` permits only 32-bit and 64-bit targets.
#[must_use]
pub(crate) const fn usize_to_u64(value: usize) -> u64 {
    value as u64
}

/// Converts a `u64` offset to `usize`, returning `None` when it exceeds `usize::MAX`.
#[must_use]
pub(crate) fn u64_to_usize(value: u64) -> Option<usize> {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_le_bytes();
    let lo0 = usize::from(u16::from_le_bytes([b0, b1]));
    let lo1 = usize::from(u16::from_le_bytes([b2, b3]));
    let hi0 = usize::from(u16::from_le_bytes([b4, b5]));
    let hi1 = usize::from(u16::from_le_bytes([b6, b7]));
    let low = lo0 | (lo1 << 16);
    let high = hi0 | (hi1 << 16);
    // On 32-bit targets `((high << 16) << 16)` shifts out to zero and the check below fails for `>= 2^32`.
    let combined = low | ((high << 16) << 16);
    if usize_to_u64(combined) == value {
        Some(combined)
    } else {
        None
    }
}

/// Exactly the eleven fixed-width primitives. Signed and unsigned types remain distinct.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum Xcdr2Primitive {
    /// 8-bit signed integer.
    I8,
    /// 8-bit unsigned integer.
    U8,
    /// 16-bit signed integer.
    I16,
    /// 16-bit unsigned integer.
    U16,
    /// 32-bit signed integer.
    I32,
    /// 32-bit unsigned integer.
    U32,
    /// 64-bit signed integer.
    I64,
    /// 64-bit unsigned integer.
    U64,
    /// 32-bit IEEE 754 bit pattern.
    F32,
    /// 64-bit IEEE 754 bit pattern.
    F64,
    /// Boolean octet, 0 or 1.
    Boolean,
}

impl Xcdr2Primitive {
    /// Wire width of one element in octets (`width`).
    #[must_use]
    pub const fn width(self) -> u64 {
        match self.byte_width() {
            1 => 1,
            2 => 2,
            4 => 4,
            _ => 8,
        }
    }

    /// [`width`](Self::width) as one octet.
    ///
    /// The only match on the primitive kind with a different result per width. It returns an
    /// octet and stays out of line so that the compiler can use a constant table, and callers
    /// branch on the width instead of dispatching on the variant.
    #[inline(never)]
    pub(crate) const fn byte_width(self) -> u8 {
        match self {
            Self::I8 | Self::U8 | Self::Boolean => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }

    /// Zero octets inserted before an element at body offset `position` (`gap`).
    ///
    /// Alignment is the element width capped at four. The body starts eight octets into the
    /// frame, so offsets relative to the body and to the frame give the same gap.
    #[must_use]
    pub const fn gap(self, position: u64) -> u64 {
        // Branch on the width rather than on the eleven variants (see `byte_width`).
        match self.width() {
            1 => 0,
            2 => position % 2,
            _ => padding(position),
        }
    }

    /// Whether `bits` fits this primitive's width. Boolean words are restricted to 0 and 1.
    #[must_use]
    pub const fn admits(self, bits: u64) -> bool {
        // Branch on the width rather than on the eleven variants (see `byte_width`).
        if let Self::Boolean = self {
            return bits <= 1;
        }
        match self.width() {
            1 => bits <= 0xff,
            2 => bits <= 0xffff,
            4 => bits <= 0xffff_ffff,
            _ => true,
        }
    }
}

/// Zero through three trailing octets that restore four-octet alignment (`padding`).
#[must_use]
pub const fn padding(length: u64) -> u64 {
    // Cannot wrap: `length % 4 <= 3`.
    4u64.wrapping_sub(length % 4) % 4
}

/// Whether every octet is a Boolean word, 0 or 1.
#[must_use]
pub(crate) fn boolean_octets(octets: &[u8]) -> bool {
    let mut index = 0usize;
    while let Some(octet) = octets.get(index) {
        if *octet > 1 {
            return false;
        }
        // Cannot wrap: `index < octets.len()`.
        index = index.wrapping_add(1);
    }
    true
}

/// Whether every octet is zero.
#[must_use]
pub(crate) fn zero_octets(octets: &[u8]) -> bool {
    let mut index = 0usize;
    while let Some(octet) = octets.get(index) {
        if *octet != 0 {
            return false;
        }
        // Cannot wrap: `index < octets.len()`.
        index = index.wrapping_add(1);
    }
    true
}

/// `width` times the product of `dimensions`, for a width of at most eight.
///
/// Returns `None` when a dimension is zero or the size reaches 2^32.
fn array_size(width: u64, dimensions: &[u32]) -> Option<u64> {
    let mut total = width;
    let mut index = 0usize;
    while let Some(dimension) = dimensions.get(index) {
        if *dimension == 0 {
            return None;
        }
        // Cannot wrap: `total < 2^32` and `dimension < 2^32`.
        total = total.wrapping_mul(u64::from(*dimension));
        if total >= LENGTH_LIMIT {
            return None;
        }
        // Cannot wrap: `index < dimensions.len()`.
        index = index.wrapping_add(1);
    }
    Some(total)
}

/// One declared member (`Field`). Dimensions are outermost first; an empty list is a scalar.
///
/// The name is compared octet for octet. Arrays carry no count or per-element header and
/// their elements are packed with the last index varying fastest.
///
/// Start from [`scalar`](Self::scalar) or [`array`](Self::array) and override the rest:
///
/// ```
/// use up_wire_xcdrv2::{Xcdr2Field, Xcdr2Primitive};
/// const SPEED: Xcdr2Field<'static> = Xcdr2Field {
///     mandatory: true,
///     ..Xcdr2Field::scalar("speed".as_bytes(), Xcdr2Primitive::U16)
/// };
/// assert_eq!(SPEED.size(), Some(2));
/// ```
// Comparing `Option<&[u8]>` would add an external axiom to the proof model, and only callers
// compare declarations, so equality is compiled out for Charon.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq))]
pub struct Xcdr2Field<'a> {
    /// Declared member name, compared octet for octet.
    pub label: &'a [u8],
    /// Element primitive.
    pub kind: Xcdr2Primitive,
    /// Outer to inner array sizes.
    pub dimensions: &'a [u32],
    /// Forbid skipping or defaulting this member across versions.
    pub mandatory: bool,
    /// Optional typed fallback bits for an older writer that lacks this member.
    pub default_bits: Option<&'a [u8]>,
}

/// Prints the name as text and the default as a length.
#[cfg(not(charon))]
impl core::fmt::Debug for Xcdr2Field<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Xcdr2Field")
            .field("label", &format_args!("\"{}\"", self.label.escape_ascii()))
            .field("kind", &self.kind)
            .field("dimensions", &self.dimensions)
            .field("mandatory", &self.mandatory)
            .field("default_len", &self.default_bits.map(<[u8]>::len))
            .finish()
    }
}

/// An optional scalar member without a default, named by a string.
///
/// In a `const`, use [`Xcdr2Field::scalar`] with `"name".as_bytes()`.
impl<'a> From<(&'a str, Xcdr2Primitive)> for Xcdr2Field<'a> {
    #[inline]
    fn from((name, kind): (&'a str, Xcdr2Primitive)) -> Self {
        Self::scalar(name.as_bytes(), kind)
    }
}

impl<'a> Xcdr2Field<'a> {
    /// A scalar member: optional, without a default.
    pub const fn scalar(label: &'a [u8], kind: Xcdr2Primitive) -> Self {
        Self::array(label, kind, &[])
    }

    /// An array member with the given outer to inner sizes: optional, without a default.
    pub const fn array(label: &'a [u8], kind: Xcdr2Primitive, dimensions: &'a [u32]) -> Self {
        Self {
            label,
            kind,
            dimensions,
            mandatory: false,
            default_bits: None,
        }
    }

    /// Octets occupied by the member (`size`): width times the product of the dimensions.
    ///
    /// Returns `None` when a dimension is zero or the size reaches 2^32, that is, when there is
    /// no such member. [`SizeClass::new`](crate::SizeClass::new) names the reason.
    #[must_use]
    pub fn size(&self) -> Option<u64> {
        array_size(self.kind.width(), self.dimensions)
    }

    /// Whether `bits` holds exactly this member's octets with legal Boolean words
    /// (`validBits`). Always false when [`size`](Self::size) is `None`.
    #[must_use]
    pub fn admits(&self, bits: &[u8]) -> bool {
        match self.size() {
            Some(size) => {
                usize_to_u64(bits.len()) == size
                    && match self.kind {
                        Xcdr2Primitive::Boolean => boolean_octets(bits),
                        _ => true,
                    }
            }
            None => false,
        }
    }

    /// Body offsets `(start, stop)` of the member when the preceding members end at `cursor`.
    ///
    /// `start` skips the alignment gap and `stop` follows the last element. Returns `None`
    /// when [`size`](Self::size) is `None` or `cursor` is not below 2^32.
    #[must_use]
    pub(crate) fn placement(&self, cursor: u64) -> Option<(u64, u64)> {
        if cursor >= LENGTH_LIMIT {
            return None;
        }
        match self.size() {
            // Cannot wrap: every operand is below 2^32.
            Some(size) => {
                let start = cursor.wrapping_add(self.kind.gap(cursor));
                Some((start, start.wrapping_add(size)))
            }
            None => None,
        }
    }
}

/// Header layout of one encoded frame (`frame`): encapsulation octets `00 09`, options with
/// the padding count in the low two bits of octet three, the little-endian DHEADER, then
/// [`body_length`](Self::body_length) body octets and [`padding`](Self::padding) zero octets.
///
/// Only [`new`](Self::new) creates a value, so the DHEADER is always below 2^32. The header,
/// padding and length are derived from it and cannot disagree. The field is private:
///
/// ```compile_fail,E0451
/// let forged = up_wire_xcdrv2::Xcdr2Encoded { delimiter: u64::MAX };
/// ```
///
/// ```compile_fail,E0616
/// fn forge(mut encoded: up_wire_xcdrv2::Xcdr2Encoded) {
///     encoded.delimiter = u64::MAX;
/// }
/// ```
///
/// Use it to plan a transmission. [`SizeClass::extent`](crate::SizeClass::extent) gives the
/// same length for a whole declaration.
///
/// ```
/// use up_wire_xcdrv2::Xcdr2Encoded;
/// let widest = Xcdr2Encoded::new(u64::from(u32::MAX));
/// assert_eq!(widest.map(|encoded| encoded.length()), Some(4_294_967_304));
/// assert!(Xcdr2Encoded::new(1 << 32).is_none());
/// ```
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub struct Xcdr2Encoded {
    /// DHEADER value, below 2^32.
    delimiter: u64,
}

impl Xcdr2Encoded {
    /// Header for a body of `body_length` octets, or `None` when it does not fit the DHEADER.
    #[must_use]
    pub const fn new(body_length: u64) -> Option<Self> {
        if body_length >= LENGTH_LIMIT {
            return None;
        }
        Some(Self {
            delimiter: body_length,
        })
    }

    /// Encapsulation, options and DHEADER octets.
    #[must_use]
    pub const fn header(&self) -> [u8; 8] {
        let body_length = self.delimiter;
        let [b0, b1, b2, b3, ..] = body_length.to_le_bytes();
        let [pad, ..] = padding(body_length).to_le_bytes();
        [0, 9, 0, pad, b0, b1, b2, b3]
    }

    /// DHEADER value: body octets including internal alignment, excluding headers and pad.
    #[must_use]
    pub const fn body_length(&self) -> u64 {
        self.delimiter
    }

    /// Trailing zero octets after the body.
    #[must_use]
    pub const fn padding(&self) -> u64 {
        padding(self.delimiter)
    }

    /// Complete frame length: both headers, the body and the trailing padding.
    #[must_use]
    pub const fn length(&self) -> u64 {
        // Cannot wrap: `new` keeps the DHEADER below 2^32, so the sum stays below 2^33.
        self.delimiter
            .wrapping_add(8)
            .wrapping_add(padding(self.delimiter))
    }
}
