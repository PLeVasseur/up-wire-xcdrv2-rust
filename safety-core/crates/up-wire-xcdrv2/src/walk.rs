// SPDX-License-Identifier: Apache-2.0
//! Bounded loops over the declared members.
//!
//! The pinned Aeneas does not translate a loop that itself holds `&[Xcdr2Field<'_>]`, because
//! the slice elements contain borrows. Here the loop only holds an opaque `S`, and the borrows
//! stay inside its one-member step. No walk is recursive.

/// What to do with one member while walking the declaration.
pub(crate) trait MemberStep {
    /// Reason the walk stops early. `Copy` keeps drop glue out of the generic loop.
    type Refusal: Copy;

    /// Handles member `index`, whose alignment gap starts at body offset `cursor`. Returns the
    /// body offset for the next member. Walks that need no offset return `cursor`.
    fn step(&self, index: usize, cursor: u64) -> Result<u64, Self::Refusal>;
}

/// Runs `member` for the indices `start..stop` in order and returns the last offset, or the
/// first refusal.
pub(crate) fn walk<S: MemberStep>(
    member: &S,
    start: usize,
    stop: usize,
    offset: u64,
) -> Result<u64, S::Refusal> {
    let mut index = start;
    let mut cursor = offset;
    while index < stop {
        match member.step(index, cursor) {
            Ok(next) => cursor = next,
            Err(refusal) => return Err(refusal),
        }
        // Cannot wrap: `index < stop`.
        index = index.wrapping_add(1);
    }
    Ok(cursor)
}

/// Writes one member of a checked value.
pub(crate) trait MemberWrite {
    /// Writes member `index` into the frame `out`, when its alignment gap starts at body offset
    /// `cursor`. Returns the body offset after the member.
    fn write(&self, index: usize, cursor: u64, out: &mut [u8]) -> u64;
}

/// Writes the first `count` members in order from body offset zero.
pub(crate) fn write_members<W: MemberWrite>(member: &W, count: usize, out: &mut [u8]) {
    let mut index = 0usize;
    let mut cursor = 0u64;
    while index < count {
        cursor = member.write(index, cursor, out);
        // Cannot wrap: `index < count`.
        index = index.wrapping_add(1);
    }
}
