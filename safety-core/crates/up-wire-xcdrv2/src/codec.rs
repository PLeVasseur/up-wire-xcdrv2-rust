// SPDX-License-Identifier: Apache-2.0
//! Encoder and decoder for one validated writer declaration.
//!
//! Corresponds to `wellFormed`, `pack`, `frame`, `encode`, `delimiter`, `trailer`,
//! `structural`, `bodyBytes`, `scan`, `extract` and `decode` in `UPProtocol.Wires.XCDR2`, for
//! an endpoint whose reader is the only approved writer. The decoder runs all five
//! structural checks and the whole Boolean scan before it returns the body, and member
//! views are then cut from that body (`materialize` without defaults).

use crate::bounds::{body_length, CodecBounds, SetupError, SizeClass};
use crate::primitive::{
    boolean_octets, u64_to_usize, usize_to_u64, zero_octets, Xcdr2Encoded, Xcdr2Field,
    Xcdr2Primitive,
};
use crate::walk::{walk, write_members, MemberStep, MemberWrite};
use up_core::{UStatusCode, WireCodec, WireFormatId};

/// Minimum private-use wire format identifier admitted for XCDR2 (`0xF000`,
/// `UPProtocol.Wires.Rpc.isPrivateId`).
pub const XCDR2_FORMAT_ID_MIN: u16 = 0xF000;

/// Maximum private-use wire format identifier admitted for XCDR2 (`0xFFFE`,
/// `UPProtocol.Wires.Rpc.isPrivateId`).
pub const XCDR2_FORMAT_ID_MAX: u16 = 0xFFFE;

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
    /// The four-octet encapsulation header is not canonical `00 09 00 <0..=3>`.
    Encapsulation,
    /// The length differs from eight plus the DHEADER plus the options padding count.
    LengthMismatch,
    /// The length is not a multiple of four.
    Misaligned,
    /// The DHEADER matches no approved writer's body length.
    UnknownWriter,
    /// An alignment gap or trailing padding octet is nonzero.
    NonZeroPadding,
    /// A Boolean octet other than 0 or 1.
    InvalidBoolean,
}

impl Xcdr2Error {
    /// Map an XCDR2 codec refusal to its canonical non-success [`UStatusCode`]
    /// (`UPProtocol.Wires.Serialized.Failure.status`).
    pub const fn to_status_code(self) -> UStatusCode {
        match self {
            Self::OutputTooSmall => UStatusCode::OUT_OF_RANGE,
            Self::ValueCount
            | Self::InvalidValue { .. }
            | Self::Truncated
            | Self::Encapsulation
            | Self::LengthMismatch
            | Self::Misaligned
            | Self::UnknownWriter
            | Self::NonZeroPadding
            | Self::InvalidBoolean => UStatusCode::INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for Xcdr2Error {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ValueCount => f.write_str("value count differs from the member count"),
            Self::InvalidValue { index } => write!(
                f,
                "value for member {index} has the wrong length or an illegal Boolean"
            ),
            Self::OutputTooSmall => f.write_str("output buffer is shorter than the frame"),
            Self::Truncated => f.write_str("frame ends inside its eight-octet header"),
            Self::Encapsulation => {
                f.write_str("encapsulation header is not canonical appendable little-endian XCDR2")
            }
            Self::LengthMismatch => f.write_str("frame length disagrees with its header"),
            Self::Misaligned => f.write_str("frame length is not a multiple of four"),
            Self::UnknownWriter => f.write_str("body length matches no approved writer"),
            Self::NonZeroPadding => f.write_str("a padding octet is nonzero"),
            Self::InvalidBoolean => f.write_str("a Boolean octet is neither 0 nor 1"),
        }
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
fn place(out: &mut [u8], offset: u64, octets: &[u8]) {
    let Some(start) = u64_to_usize(offset) else {
        return;
    };
    let Some(stop) = start.checked_add(octets.len()) else {
        return;
    };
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
        let Some(length) = u64_to_usize(extent) else {
            return Err(Xcdr2Error::OutputTooSmall);
        };
        if length > out.len() {
            return Err(Xcdr2Error::OutputTooSmall);
        }
        // Unreachable refusal: setup bounds the body below 2^32.
        let Some(encoded) = Xcdr2Encoded::new(self.wire.sizes.body_length()) else {
            return Err(Xcdr2Error::OutputTooSmall);
        };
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

/// Refuses any member with a nonzero alignment gap or a Boolean octet other than 0 or 1 (`scan`).
struct BodyScan<'a> {
    fields: &'a [Xcdr2Field<'a>],
    body: &'a [u8],
}

impl MemberStep for BodyScan<'_> {
    type Refusal = Xcdr2Error;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, Xcdr2Error> {
        let Some(field) = self.fields.get(index) else {
            return Ok(cursor);
        };
        let Some((start, stop)) = field.placement(cursor) else {
            return Err(Xcdr2Error::InvalidBoolean);
        };
        let (Some(gap_start), Some(field_start), Some(field_stop)) = (
            u64_to_usize(cursor),
            u64_to_usize(start),
            u64_to_usize(stop),
        ) else {
            return Err(Xcdr2Error::InvalidBoolean);
        };
        match self.body.get(gap_start..field_start) {
            Some(gap) => {
                if !zero_octets(gap) {
                    return Err(Xcdr2Error::NonZeroPadding);
                }
            }
            None => return Err(Xcdr2Error::NonZeroPadding),
        }
        if let Xcdr2Primitive::Boolean = field.kind {
            match self.body.get(field_start..field_stop) {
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
    /// Checks in order: length at least eight, canonical encapsulation header `00 09 00 <0..=3>`,
    /// length equal to eight plus the DHEADER plus the options padding count, length a multiple of
    /// four, DHEADER equal to the declared body length, zero trailing padding, and for every member
    /// zero alignment-gap octets and legal Boolean octets. The final padding is never part of the
    /// body.
    ///
    /// # Errors
    ///
    /// The first failing check, in the order of the [`Xcdr2Error`] variants from `Truncated` on.
    pub fn decode<'b>(&self, frame: &'b [u8]) -> Result<DecodedBody<'a, 'b>, Xcdr2Error> {
        let length = usize_to_u64(frame.len());
        if length < 8 {
            return Err(Xcdr2Error::Truncated);
        }
        if octet(frame, 0) != 0
            || octet(frame, 1) != 9
            || octet(frame, 2) != 0
            || octet(frame, 3) >= 4
        {
            return Err(Xcdr2Error::Encapsulation);
        }
        let declared = delimiter(frame);
        // Cannot wrap: `declared < 2^32` and `octet(frame, 3) < 4`.
        if length != declared.wrapping_add(8).wrapping_add(octet(frame, 3)) {
            return Err(Xcdr2Error::LengthMismatch);
        }
        if !length.is_multiple_of(4) {
            return Err(Xcdr2Error::Misaligned);
        }
        if declared != self.wire.sizes.body_length() {
            return Err(Xcdr2Error::UnknownWriter);
        }
        // The body ends within `frame` because `length >= declared + 8`.
        let Some(body_end) = u64_to_usize(declared.wrapping_add(8)) else {
            return Err(Xcdr2Error::LengthMismatch);
        };
        let Some(body) = frame.get(8..body_end) else {
            return Err(Xcdr2Error::LengthMismatch);
        };
        let Some(trailer) = frame.get(body_end..) else {
            return Err(Xcdr2Error::LengthMismatch);
        };
        if !zero_octets(trailer) {
            return Err(Xcdr2Error::NonZeroPadding);
        }
        let fields = self.wire.members;
        match walk(&BodyScan { fields, body }, 0, fields.len(), 0) {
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
                Some((start, stop)) => match (u64_to_usize(start), u64_to_usize(stop)) {
                    (Some(a), Some(b)) => octets.get(a..b),
                    _ => None,
                },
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
    /// Number of unread members remaining in this view.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.body.wire.members.len().saturating_sub(self.index)
    }

    /// Octets of the next member (`extract`), or `None` after the last one.
    pub fn next_member(&mut self) -> Option<&'b [u8]> {
        let Some(field) = self.body.wire.members.get(self.index) else {
            return None;
        };
        let Some((start, stop)) = field.placement(self.cursor) else {
            return None;
        };
        let (Some(a), Some(b)) = (u64_to_usize(start), u64_to_usize(stop)) else {
            return None;
        };
        let octets: &'b [u8] = self.body.octets;
        // Cannot wrap: `index < fields.len()`.
        self.index = self.index.wrapping_add(1);
        self.cursor = stop;
        octets.get(a..b)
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
        let left = self.remaining();
        (left, Some(left))
    }
}

#[cfg(not(charon))]
impl ExactSizeIterator for MemberViews<'_, '_> {}

#[cfg(not(charon))]
impl core::iter::FusedIterator for MemberViews<'_, '_> {}

/// Fixed-capacity owned buffer holding canonical XCDR2 body octets (internal
/// alignment gaps zeroed, excluding the eight-octet encapsulation/DHEADER
/// prefix and trailing frame padding).
///
/// Serves as [`WireCodec::Message`] for [`Xcdr2Codec`]. `Debug` prints lengths
/// only, because body octets may be confidential.
#[must_use]
#[derive(Clone)]
pub struct Xcdr2BodyBuf<const MAX_BODY: usize> {
    bytes: [u8; MAX_BODY],
    len: usize,
}

impl<const MAX_BODY: usize> Xcdr2BodyBuf<MAX_BODY> {
    /// An empty zeroed body buffer.
    pub const fn new() -> Self {
        Self {
            bytes: [0u8; MAX_BODY],
            len: 0,
        }
    }

    /// Number of active body octets stored in this buffer.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the buffer currently holds zero body octets.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The stored body octets.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        match self.bytes.as_slice().get(..self.len) {
            Some(octets) => octets,
            // Unreachable: every writer maintains `self.len <= MAX_BODY`.
            None => &[],
        }
    }

    /// Zero every stored octet and reset the active length to zero.
    pub fn clear(&mut self) {
        self.bytes.as_mut_slice().fill(0);
        self.len = 0;
    }
}

impl<const MAX_BODY: usize> Default for Xcdr2BodyBuf<MAX_BODY> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const MAX_BODY: usize> PartialEq for Xcdr2BodyBuf<MAX_BODY> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.as_bytes() == other.as_bytes()
    }
}

impl<const MAX_BODY: usize> Eq for Xcdr2BodyBuf<MAX_BODY> {}

#[cfg(not(charon))]
impl<const MAX_BODY: usize> core::hash::Hash for Xcdr2BodyBuf<MAX_BODY> {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.as_bytes().hash(state);
    }
}

#[cfg(not(charon))]
impl<const MAX_BODY: usize> core::fmt::Debug for Xcdr2BodyBuf<MAX_BODY> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Xcdr2BodyBuf")
            .field("len", &self.len)
            .field("capacity", &MAX_BODY)
            .finish()
    }
}

/// Writes checked member values directly into a zeroed body buffer starting at offset 0.
struct BodyPack<'a> {
    fields: &'a [Xcdr2Field<'a>],
    values: &'a [&'a [u8]],
}

impl MemberWrite for BodyPack<'_> {
    /// Leaves the gap untouched and copies the value after it, relative to body offset 0 (`pack`).
    fn write(&self, index: usize, cursor: u64, out: &mut [u8]) -> u64 {
        if let (Some(field), Some(bits)) = (self.fields.get(index), self.values.get(index)) {
            if let Some((start, stop)) = field.placement(cursor) {
                place(out, start, bits);
                return stop;
            }
        }
        // Unreachable: only accepted declarations with checked values are written.
        cursor
    }
}

/// [`WireCodec`] binding a validated [`Xcdr2Wire`] to its deployment-agreed
/// private-use [`WireFormatId`] (`0xF000..=0xFFFE`) over fixed-capacity
/// [`Xcdr2BodyBuf`] messages.
///
/// Composes directly with `up_core::wire::encode_framed` and
/// `up_core::wire::decode_framed`.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Xcdr2Codec<'a, const MAX_BODY: usize> {
    wire: Xcdr2Wire<'a>,
    format: WireFormatId,
}

impl<'a, const MAX_BODY: usize> Xcdr2Codec<'a, MAX_BODY> {
    /// Pair a validated [`Xcdr2Wire`] with its deployment-agreed private-use
    /// [`WireFormatId`] (`0xF000..=0xFFFE`, `UPProtocol.Wires.Rpc.isPrivateId`).
    ///
    /// # Errors
    ///
    /// * [`UStatusCode::INVALID_ARGUMENT`] when `format.0` is outside
    ///   `0xF000..=0xFFFE`.
    /// * [`UStatusCode::OUT_OF_RANGE`] when the wire's body length exceeds
    ///   `MAX_BODY`.
    pub fn new(wire: Xcdr2Wire<'a>, format: WireFormatId) -> Result<Self, UStatusCode> {
        if format.0 < XCDR2_FORMAT_ID_MIN || format.0 > XCDR2_FORMAT_ID_MAX {
            return Err(UStatusCode::INVALID_ARGUMENT);
        }
        if wire.sizes.body_length() > usize_to_u64(MAX_BODY) {
            return Err(UStatusCode::OUT_OF_RANGE);
        }
        Ok(Self { wire, format })
    }

    /// The underlying validated declaration and size class.
    pub const fn wire(&self) -> Xcdr2Wire<'a> {
        self.wire
    }

    /// The validated private-use wire format identifier.
    pub const fn format(&self) -> WireFormatId {
        self.format
    }

    /// Pack one value per member directly into `out` (`pack`), leaving `out`
    /// untouched on refusal.
    ///
    /// # Errors
    ///
    /// In this order: [`Xcdr2Error::ValueCount`], [`Xcdr2Error::InvalidValue`],
    /// [`Xcdr2Error::OutputTooSmall`].
    pub fn pack(
        &self,
        values: &[&[u8]],
        out: &mut Xcdr2BodyBuf<MAX_BODY>,
    ) -> Result<(), Xcdr2Error> {
        let fields = self.wire.members;
        if fields.len() != values.len() {
            return Err(Xcdr2Error::ValueCount);
        }
        let check = MemberValues { fields, values };
        match walk(&check, 0, fields.len(), 0) {
            Ok(_) => {}
            Err(error) => return Err(error),
        }
        let Some(body_len) = u64_to_usize(self.wire.sizes.body_length()) else {
            return Err(Xcdr2Error::OutputTooSmall);
        };
        if body_len > MAX_BODY {
            return Err(Xcdr2Error::OutputTooSmall);
        }
        let storage = out.bytes.as_mut_slice();
        storage.fill(0);
        let packer = BodyPack { fields, values };
        write_members(&packer, fields.len(), storage);
        out.len = body_len;
        Ok(())
    }

    /// Validate `body` against this codec's declaration and return a checked
    /// [`DecodedBody`] view for member extraction.
    ///
    /// # Errors
    ///
    /// [`Xcdr2Error::LengthMismatch`], [`Xcdr2Error::NonZeroPadding`], or
    /// [`Xcdr2Error::InvalidBoolean`].
    pub fn view<'b>(
        &self,
        body: &'b Xcdr2BodyBuf<MAX_BODY>,
    ) -> Result<DecodedBody<'a, 'b>, Xcdr2Error> {
        if usize_to_u64(body.len) != self.wire.sizes.body_length() {
            return Err(Xcdr2Error::LengthMismatch);
        }
        let Some(octets) = body.bytes.as_slice().get(..body.len) else {
            return Err(Xcdr2Error::LengthMismatch);
        };
        let fields = self.wire.members;
        match walk(
            &BodyScan {
                fields,
                body: octets,
            },
            0,
            fields.len(),
            0,
        ) {
            Ok(_) => Ok(DecodedBody {
                wire: self.wire,
                octets,
            }),
            Err(error) => Err(error),
        }
    }
}

impl<const MAX_BODY: usize> WireCodec for Xcdr2Codec<'_, MAX_BODY> {
    type Message = Xcdr2BodyBuf<MAX_BODY>;

    fn wire_format(&self) -> WireFormatId {
        self.format
    }

    fn encode(&self, msg: &Self::Message, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let body = match self.view(msg) {
            Ok(body) => body,
            Err(error) => return Err(error.to_status_code()),
        };
        let extent = self.wire.sizes.extent();
        let Some(length) = u64_to_usize(extent) else {
            return Err(UStatusCode::OUT_OF_RANGE);
        };
        if length > out.len() {
            return Err(UStatusCode::OUT_OF_RANGE);
        }
        // Unreachable refusal: setup bounds the body below 2^32.
        let Some(encoded) = Xcdr2Encoded::new(self.wire.sizes.body_length()) else {
            return Err(UStatusCode::OUT_OF_RANGE);
        };
        match out.get_mut(..length) {
            Some(frame) => frame.fill(0),
            None => return Err(UStatusCode::OUT_OF_RANGE),
        }
        place(out, 0, &encoded.header());
        place(out, 8, body.as_bytes());
        Ok(length)
    }

    fn decode_into(&self, bytes: &[u8], out: &mut Self::Message) -> Result<(), UStatusCode> {
        let body = match self.wire.decoder().decode(bytes) {
            Ok(body) => body,
            Err(error) => return Err(error.to_status_code()),
        };
        let octets = body.as_bytes();
        let body_len = octets.len();
        if body_len > MAX_BODY {
            return Err(UStatusCode::OUT_OF_RANGE);
        }
        let storage = out.bytes.as_mut_slice();
        storage.fill(0);
        match storage.get_mut(..body_len) {
            Some(dst) => dst.copy_from_slice(octets),
            None => return Err(UStatusCode::OUT_OF_RANGE),
        }
        out.len = body_len;
        Ok(())
    }
}
