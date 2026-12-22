// SPDX-License-Identifier: Apache-2.0
//! Encoder and decoder for one validated writer declaration.
//!
//! Corresponds to `wellFormed`, `pack`, `frame`, `encode`, `delimiter`, `trailer`,
//! `structural`, `bodyBytes`, `scan`, `extract` and `decode` in `UPProtocol.Wires.XCDR2`, for
//! an endpoint whose reader is the only approved writer. The decoder runs all five
//! structural checks and the whole Boolean scan before it returns the body, and member
//! views are then cut from that body (`materialize` without defaults).

use crate::bounds::{body_length, CodecBounds, SetupError, SizeClass};
use crate::primitive::{boolean_octets, Xcdr2Encoded, Xcdr2Field, Xcdr2Primitive};
use crate::walk::{walk, write_members, MemberStep, MemberWrite};

/// Reason an encode or decode call is refused. Nothing is published on refusal.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum Xcdr2Error {
    /// The number of values to encode differs from the number of members.
    ValueCount,
    /// The value for member `index` has the wrong length or a Boolean octet other than 0 or 1.
    /// This is the first such member.
    InvalidValue {
        /// Position of the member in the declaration.
        index: usize,
    },
    /// The caller's output is shorter than the frame.
    OutputTooSmall,
    /// Fewer than eight octets, so no DHEADER is present.
    Truncated,
    /// The first two octets are not `00 09`.
    Encapsulation,
    /// The length differs from eight plus the DHEADER plus the options padding count.
    LengthMismatch,
    /// The length is not a multiple of four.
    Misaligned,
    /// The DHEADER matches no approved writer's body length.
    UnknownWriter,
    /// A Boolean octet other than 0 or 1.
    InvalidBoolean,
}

#[cfg(not(charon))]
impl core::fmt::Display for Xcdr2Error {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.pad(match self {
            Self::ValueCount => "value count differs from the member count",
            Self::InvalidValue { index } => return pad_invalid_value(*index, f),
            Self::OutputTooSmall => "output buffer is shorter than the frame",
            Self::Truncated => "frame ends inside its eight-octet header",
            Self::Encapsulation => "encapsulation is not appendable little-endian XCDR2",
            Self::LengthMismatch => "frame length disagrees with its header",
            Self::Misaligned => "frame length is not a multiple of four",
            Self::UnknownWriter => "body length matches no approved writer",
            Self::InvalidBoolean => "a Boolean octet is neither 0 nor 1",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for Xcdr2Error {}

/// A writer declaration accepted at setup together with its size class.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Xcdr2Wire<'a> {
    members: &'a [Xcdr2Field<'a>],
    sizes: SizeClass,
}

/// Encoder for one [`Xcdr2Wire`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Xcdr2Encoder<'a> {
    wire: Xcdr2Wire<'a>,
}

/// Decoder for one [`Xcdr2Wire`], whose reader is its only approved writer.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Xcdr2Decoder<'a> {
    wire: Xcdr2Wire<'a>,
}

impl<'a> Xcdr2Wire<'a> {
    /// Accept `fields` as both reader and sole writer (`ready`) within `limits`.
    ///
    /// # Errors
    ///
    /// As [`SizeClass::new`].
    pub fn new(limits: CodecBounds, fields: &'a [Xcdr2Field<'a>]) -> Result<Self, SetupError> {
        match SizeClass::new(limits, fields) {
            Ok(sizes) => Ok(Self {
                members: fields,
                sizes,
            }),
            Err(error) => Err(error),
        }
    }

    /// The accepted members in declaration order.
    #[must_use = "the accepted members have no side effect"]
    pub const fn fields(&self) -> &'a [Xcdr2Field<'a>] {
        self.members
    }

    /// Body length and complete frame extent (`maxInput`) of every frame.
    pub const fn size_class(&self) -> SizeClass {
        self.sizes
    }

    /// Encoder for this declaration.
    pub const fn encoder(&self) -> Xcdr2Encoder<'a> {
        Xcdr2Encoder { wire: *self }
    }

    /// Decoder for this declaration.
    pub const fn decoder(&self) -> Xcdr2Decoder<'a> {
        Xcdr2Decoder { wire: *self }
    }
}

/// One value per member, to be checked and then written.
struct MemberValues<'a> {
    fields: &'a [Xcdr2Field<'a>],
    values: &'a [&'a [u8]],
}

impl MemberStep for MemberValues<'_> {
    type Refusal = Xcdr2Error;

    /// Full-width, legal bits for this member (`validBits`).
    fn step(&self, index: usize, cursor: u64) -> Result<u64, Xcdr2Error> {
        if let (Some(field), Some(bits)) = (self.fields.get(index), self.values.get(index)) {
            if field.admits(bits) {
                return Ok(cursor);
            }
        }
        Err(Xcdr2Error::InvalidValue { index })
    }
}

impl MemberWrite for MemberValues<'_> {
    /// Leaves the gap untouched and copies the value after it, eight octets into `out` (`pack`).
    fn write(&self, index: usize, cursor: u64, out: &mut [u8]) -> u64 {
        if let (Some(field), Some(bits)) = (self.fields.get(index), self.values.get(index)) {
            if let Some((start, stop)) = field.placement(cursor) {
                // Cannot wrap: `start < 2^33`.
                place(out, start.wrapping_add(8), bits);
                return stop;
            }
        }
        // Unreachable: only accepted declarations with checked values are written.
        cursor
    }
}

/// Copy `octets` into `out` at `offset`. Leaves `out` unchanged when they do not fit.
///
/// Callers keep `offset + octets.len()` within `out`, so `offset` fits `usize`. A larger offset
/// would be truncated by the cast on 32-bit targets.
fn place(out: &mut [u8], offset: u64, octets: &[u8]) {
    let start = offset as usize;
    // A wrapped range is empty or out of bounds and is refused by `get_mut`.
    let stop = start.wrapping_add(octets.len());
    if let Some(target) = out.get_mut(start..stop) {
        target.copy_from_slice(octets);
    }
}

impl Xcdr2Encoder<'_> {
    /// Encode one value per member into the front of `out` (`encode`) and return the frame
    /// length, which is always [`SizeClass::extent`].
    ///
    /// Gaps and the final padding are zero. Octets of `out` past the frame are unchanged.
    ///
    /// ```
    /// use up_wire_xcdrv2::{CodecBounds, Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};
    /// let fields = [Xcdr2Field::scalar(b"on", Xcdr2Primitive::Boolean)];
    /// let wire = Xcdr2Wire::new(CodecBounds { max_size: 12 }, &fields)?;
    /// let mut out = [0xA5; 12];
    /// let refused = wire.encoder().encode_into(&[&[2]], &mut out);
    /// assert_eq!(refused, Err(Xcdr2Error::InvalidValue { index: 0 }));
    /// assert_eq!(out, [0xA5; 12]);
    /// assert_eq!(wire.encoder().encode_into(&[&[1]], &mut out), Ok(12));
    /// # Ok::<(), up_wire_xcdrv2::SetupError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// In this order: [`Xcdr2Error::ValueCount`], [`Xcdr2Error::InvalidValue`],
    /// [`Xcdr2Error::OutputTooSmall`]. `out` is then unchanged.
    pub fn encode_into(&self, values: &[&[u8]], out: &mut [u8]) -> Result<usize, Xcdr2Error> {
        let fields = self.wire.members;
        if fields.len() != values.len() {
            return Err(Xcdr2Error::ValueCount);
        }
        let value = MemberValues { fields, values };
        match walk(&value, 0, fields.len(), 0) {
            Ok(_) => {}
            Err(error) => return Err(error),
        }
        let extent = self.wire.sizes.extent();
        if extent > out.len() as u64 {
            return Err(Xcdr2Error::OutputTooSmall);
        }
        // Unreachable refusals: setup bounds the body below 2^32 and the extent fits `out`.
        let Some(encoded) = Xcdr2Encoded::new(self.wire.sizes.body_length()) else {
            return Err(Xcdr2Error::OutputTooSmall);
        };
        let length = extent as usize;
        match out.get_mut(..length) {
            Some(frame) => frame.fill(0),
            None => return Err(Xcdr2Error::OutputTooSmall),
        }
        place(out, 0, &encoded.header());
        write_members(&value, fields.len(), out);
        Ok(length)
    }
}

/// Octet `index` of `frame`, or zero when absent.
fn octet(frame: &[u8], index: usize) -> u64 {
    match frame.get(index) {
        Some(value) => u64::from(*value),
        None => 0,
    }
}

/// Unsigned little-endian DHEADER in octets four to seven (`delimiter`).
#[must_use]
pub(crate) fn delimiter(frame: &[u8]) -> u64 {
    // Cannot wrap: each term is below 2^32 and the terms occupy disjoint octets.
    octet(frame, 4)
        .wrapping_add(octet(frame, 5) << 8)
        .wrapping_add(octet(frame, 6) << 16)
        .wrapping_add(octet(frame, 7) << 24)
}

/// Refuses each Boolean member of `body` with an octet other than 0 or 1 (`scan`).
struct BooleanScan<'a> {
    fields: &'a [Xcdr2Field<'a>],
    body: &'a [u8],
}

impl MemberStep for BooleanScan<'_> {
    type Refusal = Xcdr2Error;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, Xcdr2Error> {
        let Some(field) = self.fields.get(index) else {
            return Ok(cursor);
        };
        let Some((start, stop)) = field.placement(cursor) else {
            return Err(Xcdr2Error::InvalidBoolean);
        };
        if let Xcdr2Primitive::Boolean = field.kind {
            match self.body.get(start as usize..stop as usize) {
                Some(octets) => {
                    if !boolean_octets(octets) {
                        return Err(Xcdr2Error::InvalidBoolean);
                    }
                }
                None => return Err(Xcdr2Error::InvalidBoolean),
            }
        }
        Ok(stop)
    }
}

impl<'a> Xcdr2Decoder<'a> {
    /// Check `frame` and return a view of its body (`decode`, `bodyBytes`).
    ///
    /// Checks in order: length at least eight, encapsulation `00 09`, length equal to eight
    /// plus the DHEADER plus the options padding count, length a multiple of four, DHEADER
    /// equal to the declared body length, and every Boolean octet. The final padding is never
    /// part of the body.
    ///
    /// # Errors
    ///
    /// The first failing check, in the order of the [`Xcdr2Error`] variants from `Truncated` on.
    pub fn decode<'b>(&self, frame: &'b [u8]) -> Result<DecodedBody<'a, 'b>, Xcdr2Error> {
        let length = frame.len() as u64;
        if length < 8 {
            return Err(Xcdr2Error::Truncated);
        }
        if octet(frame, 0) != 0 || octet(frame, 1) != 9 {
            return Err(Xcdr2Error::Encapsulation);
        }
        let declared = delimiter(frame);
        // Cannot wrap: the sum is below 2^33.
        if length != declared.wrapping_add(8).wrapping_add(octet(frame, 3) % 4) {
            return Err(Xcdr2Error::LengthMismatch);
        }
        if !length.is_multiple_of(4) {
            return Err(Xcdr2Error::Misaligned);
        }
        if declared != self.wire.sizes.body_length() {
            return Err(Xcdr2Error::UnknownWriter);
        }
        // The body ends within `frame` because `length >= declared + 8`.
        let Some(body) = frame.get(8..declared.wrapping_add(8) as usize) else {
            return Err(Xcdr2Error::LengthMismatch);
        };
        let fields = self.wire.members;
        match walk(&BooleanScan { fields, body }, 0, fields.len(), 0) {
            Ok(_) => Ok(DecodedBody {
                wire: self.wire,
                octets: body,
            }),
            Err(error) => Err(error),
        }
    }
}

/// A checked body, paired with the declaration `'a` it was checked against and borrowing the
/// frame `'b` it was decoded from.
///
/// Only [`Xcdr2Decoder::decode`] builds one, so members are never read from unchecked octets or
/// with another declaration's layout. `Debug` prints sizes only, because the octets may be
/// confidential.
///
/// ```compile_fail,E0451
/// let wire: up_wire_xcdrv2::Xcdr2Wire<'static> = todo!();
/// let forged = up_wire_xcdrv2::DecodedBody { wire, octets: &[] };
/// ```
///
/// The view cannot outlive the frame:
///
/// ```compile_fail,E0597
/// use up_wire_xcdrv2::{CodecBounds, SetupError, Xcdr2Wire};
/// let wire = Xcdr2Wire::new(CodecBounds { max_size: 8 }, &[])?;
/// let body = {
///     let frame = [0, 9, 0, 0, 0, 0, 0, 0];
///     wire.decoder().decode(&frame)
/// };
/// assert!(body.is_ok());
/// # Ok::<(), SetupError>(())
/// ```
// Equality of declarations is compiled out for Charon (see `Xcdr2Field`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq))]
pub struct DecodedBody<'a, 'b> {
    wire: Xcdr2Wire<'a>,
    octets: &'b [u8],
}

#[cfg(not(charon))]
impl core::fmt::Debug for DecodedBody<'_, '_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DecodedBody")
            .field("members", &self.wire.members.len())
            .field("body_len", &self.octets.len())
            .finish()
    }
}

impl<'a, 'b> DecodedBody<'a, 'b> {
    /// The body octets (`bodyBytes`), without the header and the final padding.
    #[must_use]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.octets
    }

    /// Octets of member `index` (`extract`), or `None` when there is no such member.
    ///
    /// This walks the members before `index`. To read them all, use
    /// [`members`](Self::members), which keeps its place.
    #[must_use]
    pub fn member(&self, index: usize) -> Option<&'b [u8]> {
        let fields = self.wire.members;
        let Some(field) = fields.get(index) else {
            return None;
        };
        let octets: &'b [u8] = self.octets;
        match body_length(fields, index) {
            Some(cursor) => match field.placement(cursor) {
                Some((start, stop)) => octets.get(start as usize..stop as usize),
                None => None,
            },
            None => None,
        }
    }

    /// Octets of every member in declaration order, in one pass.
    ///
    /// ```
    /// use up_wire_xcdrv2::{CodecBounds, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire};
    /// let fields = [
    ///     Xcdr2Field::scalar(b"on", Xcdr2Primitive::Boolean),
    ///     Xcdr2Field::scalar(b"level", Xcdr2Primitive::U16),
    /// ];
    /// let wire = Xcdr2Wire::new(CodecBounds { max_size: 12 }, &fields)?;
    /// let body = wire.decoder().decode(&[0, 9, 0, 0, 4, 0, 0, 0, 1, 0, 7, 0])?;
    /// assert!(body.members().eq([&[1][..], &[7, 0][..]]));
    /// # Ok::<(), Box<dyn core::error::Error>>(())
    /// ```
    pub const fn members(&self) -> MemberViews<'a, 'b> {
        MemberViews {
            body: *self,
            index: 0,
            cursor: 0,
        }
    }
}

/// Reads the members of a [`DecodedBody`] in order, in time linear in the member count.
///
/// This is an `Iterator` over the octets of each member. It is neither `Copy` nor `Clone`, because
/// a duplicate would silently keep its own place. [`DecodedBody::members`] starts a new pass.
#[must_use]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct MemberViews<'a, 'b> {
    body: DecodedBody<'a, 'b>,
    /// Next member.
    index: usize,
    /// Body offset where the next member's gap starts.
    cursor: u64,
}

impl<'b> MemberViews<'_, 'b> {
    /// Octets of the next member (`extract`), or `None` after the last one.
    pub fn next_member(&mut self) -> Option<&'b [u8]> {
        let Some(field) = self.body.wire.members.get(self.index) else {
            return None;
        };
        let Some((start, stop)) = field.placement(self.cursor) else {
            return None;
        };
        let octets: &'b [u8] = self.body.octets;
        // Cannot wrap: `index < fields.len()`.
        self.index = self.index.wrapping_add(1);
        self.cursor = stop;
        octets.get(start as usize..stop as usize)
    }
}

#[cfg(not(charon))]
impl<'b> Iterator for MemberViews<'_, 'b> {
    type Item = &'b [u8];

    #[inline]
    fn next(&mut self) -> Option<&'b [u8]> {
        self.next_member()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.body.wire.members.len().saturating_sub(self.index);
        (left, Some(left))
    }
}

#[cfg(not(charon))]
impl ExactSizeIterator for MemberViews<'_, '_> {}

#[cfg(not(charon))]
impl core::iter::FusedIterator for MemberViews<'_, '_> {}

/// Text of [`Xcdr2Error::InvalidValue`], built whole so that padding also covers the index.
#[cfg(not(charon))]
struct ErrorText {
    /// Longer than the text with a 20-digit index.
    octets: [u8; 96],
    len: usize,
}

#[cfg(not(charon))]
impl core::fmt::Write for ErrorText {
    #[inline]
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len.saturating_add(text.len());
        let Some(target) = self.octets.get_mut(self.len..end) else {
            return Err(core::fmt::Error);
        };
        // Not `copy_from_slice`, whose length check would link a panic path.
        for (slot, octet) in target.iter_mut().zip(text.as_bytes()) {
            *slot = *octet;
        }
        self.len = end;
        Ok(())
    }
}

/// Displays [`Xcdr2Error::InvalidValue`] with its member index.
#[cfg(not(charon))]
#[inline]
fn pad_invalid_value(index: usize, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let mut text = ErrorText {
        octets: [0; 96],
        len: 0,
    };
    core::fmt::Write::write_fmt(
        &mut text,
        format_args!("value for member {index} has the wrong length or an illegal Boolean"),
    )?;
    let Some(Ok(text)) = text.octets.get(..text.len).map(core::str::from_utf8) else {
        return Err(core::fmt::Error);
    };
    f.pad(text)
}
