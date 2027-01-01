// SPDX-License-Identifier: Apache-2.0
//! Setup checks for one writer declaration and its negotiated size class.
//!
//! Corresponds to `bodyLength`, `extent` and `validSchema` in `UPProtocol.Wires.XCDR2`.

use crate::primitive::{padding, Xcdr2Field, LENGTH_LIMIT};
use crate::walk::{walk, MemberStep};

/// Largest number of members in one declaration (`validSchema`).
pub(crate) const MEMBER_LIMIT: usize = 268_402_688;

/// Local bound on the complete frame, including both headers and the final padding.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub struct CodecBounds {
    /// Largest frame extent the endpoint represents (`Endpoint.maxSize`).
    pub max_size: u64,
}

/// Sizes fixed by a declaration at setup. Writers are told apart by their body length.
///
/// Only [`new`](Self::new) creates a value, so the body is below 2^32 and the extent always
/// equals eight plus the body plus its padding. The fields are private:
///
/// ```compile_fail,E0451
/// let forged = up_wire_xcdrv2::SizeClass { delimiter: 1, frame_length: 0 };
/// ```
///
/// ```compile_fail,E0616
/// fn forge(mut class: up_wire_xcdrv2::SizeClass) {
///     class.frame_length = 0;
/// }
/// ```
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub struct SizeClass {
    /// DHEADER value of every frame (`bodyLength 8`), below 2^32.
    delimiter: u64,
    /// Complete frame length (`extent`): eight plus the body plus its padding.
    frame_length: u64,
}

/// Reason a declaration is refused at setup.
///
/// [`SizeClass::new`] checks in variant order, except that the member checks of
/// `EmptyDimension` and `InvalidDefault` run member by member.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum SetupError {
    /// More than 268,402,688 members.
    TooManyFields,
    /// A dimension is zero.
    EmptyDimension,
    /// A declared default has the wrong length or an illegal Boolean octet.
    InvalidDefault,
    /// The body length reaches 2^32.
    BodyTooLarge,
    /// The complete frame exceeds [`CodecBounds::max_size`].
    ExceedsBound,
    /// Two members share a name.
    DuplicateName,
}

#[cfg(not(charon))]
impl core::fmt::Display for SetupError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::TooManyFields => "declaration has more than 268402688 members",
            Self::EmptyDimension => "a member has a zero dimension",
            Self::InvalidDefault => "a member default has the wrong length or an illegal Boolean",
            Self::BodyTooLarge => "encoded body reaches 2^32 octets",
            Self::ExceedsBound => "encoded frame exceeds the local size bound",
            Self::DuplicateName => "two members share a name",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for SetupError {}

/// Places each member after its alignment gap.
struct Layout<'a> {
    fields: &'a [Xcdr2Field<'a>],
}

impl MemberStep for Layout<'_> {
    type Refusal = SetupError;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, SetupError> {
        match self.fields.get(index) {
            Some(field) => match field.placement(cursor) {
                Some((_, stop)) => Ok(stop),
                None => Err(SetupError::BodyTooLarge),
            },
            None => Ok(cursor),
        }
    }
}

/// Body octets of the first `count` members (`bodyLength`), each after its alignment gap.
///
/// Returns `None` when a member has no size or the length reaches 2^32.
#[must_use]
pub(crate) fn body_length(fields: &[Xcdr2Field<'_>], count: usize) -> Option<u64> {
    match walk(&Layout { fields }, 0, count, 0) {
        Ok(length) => {
            if length < LENGTH_LIMIT {
                Some(length)
            } else {
                None
            }
        }
        Err(_) => None,
    }
}

/// Refuses each member named `label`.
struct LabelAbsent<'a> {
    fields: &'a [Xcdr2Field<'a>],
    label: &'a [u8],
}

impl MemberStep for LabelAbsent<'_> {
    type Refusal = SetupError;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, SetupError> {
        match self.fields.get(index) {
            Some(field) => {
                if field.label == self.label {
                    Err(SetupError::DuplicateName)
                } else {
                    Ok(cursor)
                }
            }
            None => Ok(cursor),
        }
    }
}

/// Refuses each member whose name a later member repeats.
struct DistinctNames<'a> {
    fields: &'a [Xcdr2Field<'a>],
}

impl MemberStep for DistinctNames<'_> {
    type Refusal = SetupError;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, SetupError> {
        match self.fields.get(index) {
            Some(field) => {
                let later = LabelAbsent {
                    fields: self.fields,
                    label: field.label,
                };
                // Cannot wrap: `index < fields.len()`.
                walk(&later, index.wrapping_add(1), self.fields.len(), cursor)
            }
            None => Ok(cursor),
        }
    }
}

/// Refuses each member with a zero dimension or an ill-typed default.
struct MemberChecks<'a> {
    fields: &'a [Xcdr2Field<'a>],
}

impl MemberStep for MemberChecks<'_> {
    type Refusal = SetupError;

    fn step(&self, index: usize, cursor: u64) -> Result<u64, SetupError> {
        let Some(field) = self.fields.get(index) else {
            return Ok(cursor);
        };
        if field.dimensions.contains(&0) {
            return Err(SetupError::EmptyDimension);
        }
        if let Some(bits) = field.default_bits {
            if !field.admits(bits) {
                return Err(SetupError::InvalidDefault);
            }
        }
        Ok(cursor)
    }
}

impl SizeClass {
    /// Validate one writer declaration against `limits` (`validSchema`) and fix its sizes.
    ///
    /// Requires at most 268,402,688 members, positive dimensions, well-typed defaults, unique
    /// names, a body below 2^32 octets and a complete frame within `limits.max_size`. Comparing
    /// the names takes time quadratic in the member count, so do this at setup.
    ///
    /// ```
    /// use up_wire_xcdrv2::{CodecBounds, SetupError, SizeClass, Xcdr2Field, Xcdr2Primitive};
    /// let fields = [Xcdr2Field::array(b"grid", Xcdr2Primitive::U16, &[3])];
    /// let class = SizeClass::new(CodecBounds { max_size: 16 }, &fields)?;
    /// assert_eq!((class.body_length(), class.extent()), (6, 16));
    /// assert_eq!(
    ///     SizeClass::new(CodecBounds { max_size: 15 }, &fields),
    ///     Err(SetupError::ExceedsBound)
    /// );
    /// # Ok::<(), SetupError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The first failing check, in the order given for [`SetupError`].
    pub fn new(limits: CodecBounds, fields: &[Xcdr2Field<'_>]) -> Result<Self, SetupError> {
        if fields.len() > MEMBER_LIMIT {
            return Err(SetupError::TooManyFields);
        }
        match walk(&MemberChecks { fields }, 0, fields.len(), 0) {
            Ok(_) => {}
            Err(error) => return Err(error),
        }
        let Some(body) = body_length(fields, fields.len()) else {
            return Err(SetupError::BodyTooLarge);
        };
        // Cannot wrap: `body < 2^32`.
        let extent = body.wrapping_add(8).wrapping_add(padding(body));
        if extent > limits.max_size {
            return Err(SetupError::ExceedsBound);
        }
        match walk(&DistinctNames { fields }, 0, fields.len(), 0) {
            Ok(_) => {}
            Err(error) => return Err(error),
        }
        Ok(Self {
            delimiter: body,
            frame_length: extent,
        })
    }

    /// DHEADER value of every frame for this declaration (`bodyLength 8`).
    #[must_use]
    pub const fn body_length(&self) -> u64 {
        self.delimiter
    }

    /// Complete frame length (`extent`): headers, body and padding.
    #[must_use]
    pub const fn extent(&self) -> u64 {
        self.frame_length
    }
}
