// SPDX-License-Identifier: Apache-2.0
//! What callers may rely on: traits, sizes, redaction, bound views and refusals.
//!
//! Most checks here are compile errors, so `cargo test --no-run` finds them.
use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::mem::size_of;
use up_core::WireCodec;
use up_wire_xcdrv2::{
    CodecBounds, DecodedBody, EncodedScalar, MemberViews, ScalarError, SetupError, SizeClass,
    Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Decoder, Xcdr2Encoded, Xcdr2Encoder, Xcdr2Error, Xcdr2Field,
    Xcdr2Primitive, Xcdr2Wire, XCDR2_FORMAT_ID_MIN,
};

/// Fails to compile unless each type meets every listed bound.
macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

/// Fails to compile (E0283 or E0790) if the type implements the trait: two
/// blanket impls then apply and `_` is ambiguous.
macro_rules! assert_not_impl {
    ($ty:ty: $bound:path) => {
        const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };
    };
}

/// Fails to compile unless the type is `Copy` and no larger than the budget.
macro_rules! assert_small_copy {
    ($ty:ty, $max_bytes:expr) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= $max_bytes);
            }
            check::<$ty>();
        };
    };
}

// Every public type.
assert_impl!(
    CodecBounds, SizeClass, SetupError, ScalarError, EncodedScalar, Xcdr2Primitive,
    Xcdr2Field<'static>, Xcdr2Encoded, Xcdr2Error, Xcdr2Wire<'static>, Xcdr2Encoder<'static>,
    Xcdr2Decoder<'static>, DecodedBody<'static, 'static>, MemberViews<'static, 'static>,
    Xcdr2BodyBuf<64>, Xcdr2Codec<'static, 64>
    => Send + Sync + Debug + PartialEq + Eq
);
assert_impl!(Xcdr2Primitive, CodecBounds, SizeClass, Xcdr2Encoded, EncodedScalar, Xcdr2BodyBuf<64> => Hash);
assert_impl!(SetupError, ScalarError, Xcdr2Error => Display + Error + Hash);
assert_impl!(MemberViews<'static, 'static> => ExactSizeIterator<Item = &'static [u8]>);
assert_impl!(Xcdr2BodyBuf<64> => Default + Clone);
assert_impl!(Xcdr2Codec<'static, 64> => WireCodec<Message = Xcdr2BodyBuf<64>>);

assert_small_copy!(CodecBounds, 64);
assert_small_copy!(SizeClass, 64);
assert_small_copy!(SetupError, 64);
assert_small_copy!(ScalarError, 64);
assert_small_copy!(EncodedScalar, 64);
assert_small_copy!(Xcdr2Primitive, 64);
assert_small_copy!(Xcdr2Field<'static>, 64);
assert_small_copy!(Xcdr2Encoded, 64);
assert_small_copy!(Xcdr2Error, 64);
assert_small_copy!(Xcdr2Wire<'static>, 64);
assert_small_copy!(Xcdr2Encoder<'static>, 64);
assert_small_copy!(Xcdr2Decoder<'static>, 64);
assert_small_copy!(DecodedBody<'static, 'static>, 64);
assert_small_copy!(Xcdr2Codec<'static, 64>, 64);
// A duplicate of an iterator would silently keep its own place.
assert_not_impl!(MemberViews<'_, '_>: Copy);
assert_not_impl!(MemberViews<'_, '_>: Clone);
assert_not_impl!(Xcdr2BodyBuf<64>: Copy);

// Declarations can live in a `const` or `static`.
const FIELDS: [Xcdr2Field<'static>; 2] = [
    Xcdr2Field::scalar(b"on", Xcdr2Primitive::Boolean),
    Xcdr2Field::array(b"level", Xcdr2Primitive::U16, &[2]),
];
const LIMITS: CodecBounds = CodecBounds { max_size: 64 };

/// Compiles only if the body borrows the frame and keeps the declaration, separately.
fn decode_signature<'a, 'b>(
    decoder: &Xcdr2Decoder<'a>,
    frame: &'b [u8],
) -> Result<DecodedBody<'a, 'b>, Xcdr2Error> {
    decoder.decode(frame)
}

/// Compiles only if members borrow the frame rather than the view or the declaration.
fn members_outlive_the_view<'b>(
    body: DecodedBody<'_, 'b>,
) -> (&'b [u8], Option<&'b [u8]>, Vec<&'b [u8]>) {
    (body.as_bytes(), body.member(1), body.members().collect())
}

#[test]
fn views_borrow_the_frame() -> Result<(), Box<dyn Error>> {
    let frame = [0, 9, 0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0];
    let (body, second, all) = {
        let wire = Xcdr2Wire::new(LIMITS, &FIELDS)?;
        members_outlive_the_view(decode_signature(&wire.decoder(), &frame)?)
    };
    assert!(core::ptr::eq(body, &frame[8..14]));
    assert!(second.is_some_and(|octets| core::ptr::eq(octets, &frame[10..14])));
    assert_eq!(all, [&frame[8..9], &frame[10..14]]);
    Ok(())
}

/// Compares renderings with `assert!`, so a failure does not print the payload.
fn assert_same_debug<T: Debug>(left: &T, right: &T) {
    assert!(format!("{left:?}") == format!("{right:?}"));
    assert!(format!("{left:#?}") == format!("{right:#?}"));
}

#[test]
fn debug_of_a_received_body_reveals_only_sizes() -> Result<(), Box<dyn Error>> {
    let wire = Xcdr2Wire::new(LIMITS, &FIELDS)?;
    let left = [0, 9, 0, 2, 6, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0];
    let right = [0, 9, 0, 2, 6, 0, 0, 0, 1, 0, 5, 6, 7, 8, 0, 0];
    let left = wire.decoder().decode(&left)?;
    let right = wire.decoder().decode(&right)?;
    assert!(left != right);
    assert_same_debug(&left, &right);
    assert_same_debug(&left.members(), &right.members());
    assert_eq!(
        format!("{left:?}"),
        "DecodedBody { members: 2, body_len: 6 }"
    );
    let codec = Xcdr2Codec::<16>::new(wire, up_core::WireFormatId(XCDR2_FORMAT_ID_MIN))
        .map_err(|_| "codec setup")?;
    let mut left_buf = Xcdr2BodyBuf::<16>::new();
    let mut right_buf = Xcdr2BodyBuf::<16>::new();
    codec.pack(&[&[0], &[1, 2, 3, 4]], &mut left_buf)?;
    codec.pack(&[&[1], &[5, 6, 7, 8]], &mut right_buf)?;
    assert!(left_buf != right_buf);
    assert_same_debug(&left_buf, &right_buf);
    assert_eq!(
        format!("{left_buf:?}"),
        "Xcdr2BodyBuf { len: 6, capacity: 16 }"
    );
    Ok(())
}

#[test]
fn debug_of_a_declaration_is_readable() {
    let field = Xcdr2Field {
        default_bits: Some(&[1]),
        ..Xcdr2Field::from(("on", Xcdr2Primitive::Boolean))
    };
    assert_eq!(
        format!("{field:?}"),
        "Xcdr2Field { label: \"on\", kind: Boolean, dimensions: [], mandatory: false, \
         default_len: Some(1) }"
    );
}

#[test]
fn refused_encode_leaves_the_destination_untouched() -> Result<(), SetupError> {
    let encoder = Xcdr2Wire::new(LIMITS, &FIELDS)?.encoder();
    let good: [&[u8]; 2] = [&[1], &[2, 0, 3, 0]];
    let wrong: [(&[&[u8]], Xcdr2Error); 6] = [
        (&[], Xcdr2Error::ValueCount),
        (&good[..1], Xcdr2Error::ValueCount),
        (&[&[1], &[0; 4], &[0]], Xcdr2Error::ValueCount),
        (&[&[2], &[0; 4]], Xcdr2Error::InvalidValue { index: 0 }),
        (&[&[], &[0; 5]], Xcdr2Error::InvalidValue { index: 0 }),
        (&[&[0], &[0; 5]], Xcdr2Error::InvalidValue { index: 1 }),
    ];
    for (values, error) in wrong {
        let mut out = [0xA5; 32];
        assert_eq!(encoder.encode_into(values, &mut out), Err(error));
        assert_eq!(out, [0xA5; 32]);
    }
    for short in 0..16 {
        let mut out = vec![0xA5; short];
        assert_eq!(
            encoder.encode_into(&good, &mut out),
            Err(Xcdr2Error::OutputTooSmall)
        );
        assert!(
            out.iter().all(|octet| *octet == 0xA5),
            "wrote into {short} octets"
        );
    }
    // Exact fit, then an oversized destination whose tail must survive.
    let frame = [0, 9, 0, 2, 6, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0];
    let mut exact = [0xA5; 16];
    assert_eq!(encoder.encode_into(&good, &mut exact), Ok(16));
    assert_eq!(exact, frame);
    let mut wide = [0xA5; 18];
    assert_eq!(encoder.encode_into(&good, &mut wide), Ok(16));
    assert_eq!(wide[..16], frame);
    assert_eq!(wide[16..], [0xA5; 2]);
    Ok(())
}

#[test]
fn one_pass_and_indexed_reads_agree() -> Result<(), Box<dyn Error>> {
    // Mixed widths, so that gaps differ from member to member.
    let kinds = [
        Xcdr2Primitive::U8,
        Xcdr2Primitive::F64,
        Xcdr2Primitive::Boolean,
        Xcdr2Primitive::I16,
        Xcdr2Primitive::U8,
        Xcdr2Primitive::U32,
    ];
    let names: Vec<String> = (0..kinds.len()).map(|index| index.to_string()).collect();
    let fields: Vec<Xcdr2Field<'_>> = names
        .iter()
        .zip(kinds)
        .map(|(name, kind)| Xcdr2Field::from((name.as_str(), kind)))
        .collect();
    let wire = Xcdr2Wire::new(LIMITS, &fields)?;
    let values: Vec<Vec<u8>> = kinds
        .iter()
        .map(|kind| vec![1; usize::try_from(kind.width()).unwrap_or(0)])
        .collect();
    let views: Vec<&[u8]> = values.iter().map(Vec::as_slice).collect();
    let mut out = [0; 64];
    let used = wire.encoder().encode_into(&views, &mut out)?;
    let body = wire.decoder().decode(out.split_at(used).0)?;

    let mut members = body.members();
    for (index, value) in views.iter().enumerate() {
        assert_eq!(members.len(), views.len() - index);
        assert_eq!(members.next(), Some(*value));
        assert_eq!(body.member(index), Some(*value));
    }
    assert_eq!((members.len(), members.next()), (0, None));
    assert_eq!((members.next(), members.next_member()), (None, None));
    assert_eq!(body.member(views.len()), None);
    assert_eq!(body.member(usize::MAX), None);
    Ok(())
}

#[test]
fn scalars_round_trip_at_their_own_width() {
    use Xcdr2Primitive as P;
    for (kind, width, min, max) in [
        (P::I8, 1, i64::from(i8::MIN), i64::from(i8::MAX)),
        (P::I16, 2, i64::from(i16::MIN), i64::from(i16::MAX)),
        (P::I32, 4, i64::from(i32::MIN), i64::from(i32::MAX)),
        (P::I64, 8, i64::MIN, i64::MAX),
    ] {
        for value in [min, -1, 0, 1, max] {
            let element = kind.encode_signed(value);
            assert!(element.is_ok_and(|element| {
                element.as_bytes().len() == width
                    && element.as_bytes() == value.to_le_bytes().split_at(width).0
                    && kind.decode_signed(element.as_bytes()) == Ok(value)
            }));
        }
        for outside in [min.checked_sub(1), max.checked_add(1)]
            .into_iter()
            .flatten()
        {
            assert_eq!(kind.encode_signed(outside), Err(ScalarError::OutOfRange));
        }
        assert_eq!(kind.encode_unsigned(1), Err(ScalarError::KindMismatch));
        assert_eq!(kind.decode_unsigned(&[1]), Err(ScalarError::KindMismatch));
        assert_eq!(kind.decode_signed(&[]), Err(ScalarError::LengthMismatch));
    }
    for (kind, width, max) in [
        (P::U8, 1, u64::from(u8::MAX)),
        (P::U16, 2, u64::from(u16::MAX)),
        (P::U32, 4, u64::from(u32::MAX)),
        (P::U64, 8, u64::MAX),
    ] {
        for value in [0, 1, max] {
            assert!(kind.encode_unsigned(value).is_ok_and(|element| {
                element.as_bytes() == value.to_le_bytes().split_at(width).0
                    && kind.decode_unsigned(element.as_bytes()) == Ok(value)
            }));
        }
        if let Some(outside) = max.checked_add(1) {
            assert_eq!(kind.encode_unsigned(outside), Err(ScalarError::OutOfRange));
        }
        assert_eq!(kind.encode_signed(1), Err(ScalarError::KindMismatch));
        assert_eq!(kind.decode_signed(&[1]), Err(ScalarError::KindMismatch));
        assert_eq!(kind.decode_unsigned(&[]), Err(ScalarError::LengthMismatch));
    }
    for kind in [P::F32, P::F64, P::Boolean] {
        assert_eq!(kind.encode_signed(0), Err(ScalarError::KindMismatch));
        assert_eq!(kind.encode_unsigned(0), Err(ScalarError::KindMismatch));
    }
    // The raw conversion refuses a sign-extended pattern instead of truncating it.
    assert_eq!(
        P::I16.encode_scalar(i64::from(-1_i16).cast_unsigned()),
        Err(ScalarError::OutOfRange)
    );
}

/// Stack use must not grow with the member count, in unoptimized builds either.
#[test]
fn many_members_need_little_stack() -> Result<(), Box<dyn Error>> {
    const COUNT: usize = if cfg!(miri) { 40 } else { 3000 };
    fn run() -> Result<usize, Box<dyn Error + Send + Sync>> {
        let names: Vec<[u8; 8]> = (0u64..).take(COUNT).map(u64::to_le_bytes).collect();
        let fields: Vec<Xcdr2Field<'_>> = names
            .iter()
            .map(|name| Xcdr2Field::scalar(name, Xcdr2Primitive::Boolean))
            .collect();
        let wire = Xcdr2Wire::new(CodecBounds { max_size: 4096 }, &fields)?;
        let values: Vec<&[u8]> = vec![&[1]; COUNT];
        let mut out = vec![0; 4096];
        let used = wire.encoder().encode_into(&values, &mut out)?;
        let body = wire.decoder().decode(out.split_at(used).0)?;
        assert_eq!(body.member(COUNT - 1), Some(&[1][..]));
        Ok(body.members().count())
    }
    // The former recursive walks overflowed this stack.
    let thread = std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(run)?;
    let count = thread.join().map_err(|_| "walk panicked")?;
    assert_eq!(count.map_err(|error| error.to_string())?, COUNT);
    Ok(())
}

#[test]
fn errors_display_non_empty_text() {
    fn check<E: Error + Copy>(errors: &[E]) {
        for error in errors {
            let text = error.to_string();
            assert!(!text.is_empty());
        }
    }
    check(&[
        SetupError::TooManyFields,
        SetupError::EmptyDimension,
        SetupError::InvalidDefault,
        SetupError::BodyTooLarge,
        SetupError::ExceedsBound,
        SetupError::DuplicateName,
    ]);
    check(&[
        ScalarError::KindMismatch,
        ScalarError::OutOfRange,
        ScalarError::LengthMismatch,
    ]);
    check(&[
        Xcdr2Error::ValueCount,
        Xcdr2Error::InvalidValue { index: 3 },
        Xcdr2Error::OutputTooSmall,
        Xcdr2Error::Truncated,
        Xcdr2Error::Encapsulation,
        Xcdr2Error::LengthMismatch,
        Xcdr2Error::Misaligned,
        Xcdr2Error::UnknownWriter,
        Xcdr2Error::NonZeroPadding,
        Xcdr2Error::InvalidBoolean,
    ]);
}

#[test]
fn invalid_value_text_names_the_member() {
    for index in [0, 3, usize::MAX] {
        assert_eq!(
            Xcdr2Error::InvalidValue { index }.to_string(),
            format!("value for member {index} has the wrong length or an illegal Boolean")
        );
    }
}
