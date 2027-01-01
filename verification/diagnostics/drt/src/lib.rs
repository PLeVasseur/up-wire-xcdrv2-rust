// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for `up-wire-xcdrv2`.
//!
//! Generates 660 deterministic randomized + adversarial boundary vectors across XCDR2 primitives,
//! little-endian scalars, schema setup bounds, encode/decode round-trips with alignment gaps and
//! trailing zero-padding, malformed/non-canonical frames, and `Xcdr2Codec` (`up_core::WireCodec`)
//! framing, evaluates every vector through `up-wire-xcdrv2`, and cross-checks 100%
//! verdict-for-verdict agreement against the compiled Lean 4 `up-wire-xcdrv2-drt` oracle
//! (`UPProtocol.Spec.Wires.Xcdr`, `UPProtocol.Spec.Wires.Serialized`, `UPProtocol.Spec.Wires.Rpc`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_core::wire::{NoEnvelope, WireCodec, decode_framed, encode_framed};
use up_core::{UStatusCode, WireFormatId};
use up_wire_xcdrv2::{
    CodecBounds, ScalarError, SetupError, SizeClass, XCDR2_FORMAT_ID_MAX, XCDR2_FORMAT_ID_MIN,
    Xcdr2BodyBuf, Xcdr2Codec, Xcdr2Encoded, Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
    padding,
};

/// Fixed seed (`"UPXCDRV2"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5843_4452_5632;

/// Total number of deterministic vectors enforced by the DRT harness (`>= 600`).
pub const TOTAL_VECTORS: usize = 660;

/// Number of perturbed-input live-oracle negative control probes (one per category).
pub const LIVE_NEGATIVE_CONTROLS: usize = 6;

const PRIM_VECTORS: usize = 100;
const SCALAR_VECTORS: usize = 100;
const SCHEMA_VECTORS: usize = 100;
const RT_VECTORS: usize = 120;
const DECODE_VECTORS: usize = 120;
const CODEC_VECTORS: usize = 120;

const ALL_PRIMITIVES: [Xcdr2Primitive; 11] = [
    Xcdr2Primitive::I8,
    Xcdr2Primitive::U8,
    Xcdr2Primitive::I16,
    Xcdr2Primitive::U16,
    Xcdr2Primitive::I32,
    Xcdr2Primitive::U32,
    Xcdr2Primitive::I64,
    Xcdr2Primitive::U64,
    Xcdr2Primitive::F32,
    Xcdr2Primitive::F64,
    Xcdr2Primitive::Boolean,
];

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `prim_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-wire-xcdrv2`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-wire-xcdrv2` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-wire-xcdrv2`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Owned field specification convertible to borrowed `Xcdr2Field<'_>`.
#[derive(Debug, Clone)]
struct FieldSpec {
    label: Vec<u8>,
    kind: Xcdr2Primitive,
    dimensions: Vec<u32>,
    mandatory: bool,
    default_bits: Option<Vec<u8>>,
}

impl FieldSpec {
    fn scalar(label: &[u8], kind: Xcdr2Primitive) -> Self {
        Self {
            label: label.to_vec(),
            kind,
            dimensions: Vec::new(),
            mandatory: false,
            default_bits: None,
        }
    }

    fn array(label: &[u8], kind: Xcdr2Primitive, dimensions: &[u32]) -> Self {
        Self {
            label: label.to_vec(),
            kind,
            dimensions: dimensions.to_vec(),
            mandatory: false,
            default_bits: None,
        }
    }

    fn as_field(&self) -> Xcdr2Field<'_> {
        Xcdr2Field {
            label: &self.label,
            kind: self.kind,
            dimensions: &self.dimensions,
            mandatory: self.mandatory,
            default_bits: self.default_bits.as_deref(),
        }
    }
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn range_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn next_u8(&mut self) -> u8 {
        u8::try_from(self.next_u64() & 0xff).unwrap_or(0)
    }

    fn pick_primitive(&mut self) -> Xcdr2Primitive {
        let idx = self.range_usize(ALL_PRIMITIVES.len());
        ALL_PRIMITIVES
            .get(idx)
            .copied()
            .unwrap_or(Xcdr2Primitive::U8)
    }

    fn pick_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.next_u8());
        }
        out
    }

    fn pick_valid_value(&mut self, spec: &FieldSpec) -> Result<Vec<u8>, String> {
        const MAX_GENERATED_VALUE_BYTES: u64 = 1024;
        let sz = spec
            .as_field()
            .size()
            .ok_or_else(|| "expected sized field for value generation".to_owned())?;
        if sz > MAX_GENERATED_VALUE_BYTES {
            return Err(format!(
                "field size {sz} exceeds DRT value generation bound {MAX_GENERATED_VALUE_BYTES}"
            ));
        }
        let len = usize::try_from(sz).map_err(|_| "field size exceeds usize".to_owned())?;
        let mut out = Vec::with_capacity(len);
        if spec.kind == Xcdr2Primitive::Boolean {
            for _ in 0..len {
                out.push(u8::from(self.next_bool()));
            }
        } else {
            for _ in 0..len {
                out.push(self.next_u8());
            }
        }
        Ok(out)
    }

    /// Generate a valid schema with `0..=max_fields` unique-named fields and small total body.
    fn pick_valid_schema(&mut self, max_fields: usize, allow_empty: bool) -> Vec<FieldSpec> {
        let n = if allow_empty {
            self.range_usize(max_fields.saturating_add(1))
        } else {
            self.range_usize(max_fields.max(1)).saturating_add(1)
        };
        let mut fields = Vec::with_capacity(n);
        for i in 0..n {
            let kind = self.pick_primitive();
            let dims = match self.range_u64(8) {
                0..=4 => Vec::new(),
                5 => vec![u32::try_from(self.range_u64(3).saturating_add(1)).unwrap_or(1)],
                6 => vec![
                    u32::try_from(self.range_u64(2).saturating_add(1)).unwrap_or(1),
                    u32::try_from(self.range_u64(2).saturating_add(1)).unwrap_or(1),
                ],
                _ => vec![1],
            };
            let mut spec = FieldSpec {
                label: format!("f{i}").into_bytes(),
                kind,
                dimensions: dims,
                mandatory: self.next_bool(),
                default_bits: None,
            };
            if self.range_u64(4) == 0
                && let Ok(def) = self.pick_valid_value(&spec)
            {
                spec.default_bits = Some(def);
            }
            fields.push(spec);
        }
        fields
    }
}

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn prim_code(kind: Xcdr2Primitive) -> u8 {
    match kind {
        Xcdr2Primitive::I8 => 0,
        Xcdr2Primitive::U8 => 1,
        Xcdr2Primitive::I16 => 2,
        Xcdr2Primitive::U16 => 3,
        Xcdr2Primitive::I32 => 4,
        Xcdr2Primitive::U32 => 5,
        Xcdr2Primitive::I64 => 6,
        Xcdr2Primitive::U64 => 7,
        Xcdr2Primitive::F32 => 8,
        Xcdr2Primitive::F64 => 9,
        Xcdr2Primitive::Boolean => 10,
    }
}

fn fmt_hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut s = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn fmt_val_slices(vals: &[&[u8]]) -> String {
    if vals.is_empty() {
        return "-".to_owned();
    }
    let mut out = String::new();
    for (idx, v) in vals.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str(&fmt_hex(v));
    }
    out
}

fn append_schema_tokens(dst: &mut String, schema: &[FieldSpec]) {
    let _ = write!(dst, " {}", schema.len());
    for f in schema {
        let _ = write!(
            dst,
            " {} {} {} {}",
            fmt_hex(&f.label),
            prim_code(f.kind),
            b_str(f.mandatory),
            f.dimensions.len()
        );
        for d in &f.dimensions {
            let _ = write!(dst, " {d}");
        }
        match &f.default_bits {
            None => dst.push_str(" 0"),
            Some(bits) => {
                let _ = write!(dst, " 1 {}", fmt_hex(bits));
            }
        }
    }
}

fn append_value_tokens(dst: &mut String, vals: &[Vec<u8>]) {
    let _ = write!(dst, " {}", vals.len());
    for v in vals {
        let _ = write!(dst, " {}", fmt_hex(v));
    }
}

fn setup_err_str(err: SetupError) -> &'static str {
    match err {
        SetupError::TooManyFields => "too_many_fields",
        SetupError::EmptyDimension => "empty_dimension",
        SetupError::InvalidDefault => "invalid_default",
        SetupError::BodyTooLarge => "body_too_large",
        SetupError::ExceedsBound => "exceeds_bound",
        SetupError::DuplicateName => "duplicate_name",
    }
}

fn scalar_err_str(err: ScalarError) -> &'static str {
    match err {
        ScalarError::KindMismatch => "kind_mismatch",
        ScalarError::OutOfRange => "out_of_range",
        ScalarError::LengthMismatch => "length_mismatch",
    }
}

fn xcdr2_err_tag(err: Xcdr2Error) -> String {
    match err {
        Xcdr2Error::ValueCount => "value_count".to_owned(),
        Xcdr2Error::InvalidValue { index } => format!("invalid_value:{index}"),
        Xcdr2Error::OutputTooSmall => "output_too_small".to_owned(),
        Xcdr2Error::Truncated => "truncated".to_owned(),
        Xcdr2Error::Encapsulation => "encapsulation".to_owned(),
        Xcdr2Error::LengthMismatch => "length_mismatch".to_owned(),
        Xcdr2Error::Misaligned => "misaligned".to_owned(),
        Xcdr2Error::UnknownWriter => "unknown_writer".to_owned(),
        Xcdr2Error::NonZeroPadding => "non_zero_padding".to_owned(),
        Xcdr2Error::InvalidBoolean => "invalid_boolean".to_owned(),
    }
}

/* -------------------------------------------------------------------------- */
/* Category 1: `prim`                                                         */
/* -------------------------------------------------------------------------- */

struct PrimParams {
    kind: Xcdr2Primitive,
    pos: u64,
    pad_len: u64,
    bits: u64,
    enc_body_len: u64,
    dims: Vec<u32>,
    val_bytes: Vec<u8>,
}

fn eval_prim_case(id: String, p: &PrimParams) -> DrtCase {
    let mut input = format!(
        "prim {id} {} {} {} {} {} {}",
        prim_code(p.kind),
        p.pos,
        p.pad_len,
        p.bits,
        p.enc_body_len,
        p.dims.len()
    );
    for d in &p.dims {
        let _ = write!(input, " {d}");
    }
    let _ = write!(input, " {}", fmt_hex(&p.val_bytes));

    let w = p.kind.width();
    let g = p.kind.gap(p.pos);
    let pad = padding(p.pad_len);
    let adm = p.kind.admits(p.bits);
    let enc_str = match Xcdr2Encoded::new(p.enc_body_len) {
        None => "none".to_owned(),
        Some(e) => format!(
            "ok:{}:{}:{}:{}",
            fmt_hex(&e.header()),
            e.body_length(),
            e.padding(),
            e.length()
        ),
    };
    let field = Xcdr2Field::array(b"f", p.kind, &p.dims);
    let sz_str = match field.size() {
        None => "none".to_owned(),
        Some(s) => s.to_string(),
    };
    let f_adm = field.admits(&p.val_bytes);

    let rust_verdict = format!(
        "prim {id} {w} {g} {pad} {} {enc_str} {sz_str} {}",
        b_str(adm),
        b_str(f_adm)
    );
    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn build_prim_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut cases = Vec::with_capacity(PRIM_VECTORS);
    let boundary: Vec<PrimParams> = vec![
        // All 11 primitives at alignment positions and key boundaries.
        PrimParams {
            kind: Xcdr2Primitive::I8,
            pos: 0,
            pad_len: 0,
            bits: 0xff,
            enc_body_len: 0,
            dims: vec![],
            val_bytes: vec![0x80],
        },
        PrimParams {
            kind: Xcdr2Primitive::U8,
            pos: 1,
            pad_len: 1,
            bits: 0x100,
            enc_body_len: 1,
            dims: vec![u32::MAX],
            val_bytes: vec![0],
        },
        PrimParams {
            kind: Xcdr2Primitive::I16,
            pos: 1,
            pad_len: 2,
            bits: 0xffff,
            enc_body_len: 2,
            dims: vec![2, 3],
            val_bytes: vec![0; 12],
        },
        PrimParams {
            kind: Xcdr2Primitive::U16,
            pos: 2,
            pad_len: 3,
            bits: 0x1_0000,
            enc_body_len: 3,
            dims: vec![0x8000_0000],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::I32,
            pos: 1,
            pad_len: 4,
            bits: 0xffff_ffff,
            enc_body_len: 4,
            dims: vec![],
            val_bytes: vec![1, 2, 3, 4],
        },
        PrimParams {
            kind: Xcdr2Primitive::U32,
            pos: 2,
            pad_len: 5,
            bits: 0x1_0000_0000,
            enc_body_len: 63,
            dims: vec![1, 2],
            val_bytes: vec![0; 7],
        },
        PrimParams {
            kind: Xcdr2Primitive::I64,
            pos: 3,
            pad_len: 6,
            bits: u64::MAX,
            enc_body_len: 64,
            dims: vec![],
            val_bytes: vec![0; 8],
        },
        PrimParams {
            kind: Xcdr2Primitive::U64,
            pos: 5,
            pad_len: 7,
            bits: 0,
            enc_body_len: 65,
            dims: vec![0x2000_0000],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::F32,
            pos: 6,
            pad_len: 8,
            bits: u64::from(0.5_f32.to_bits()),
            enc_body_len: u64::from(u32::MAX),
            dims: vec![],
            val_bytes: vec![0; 4],
        },
        PrimParams {
            kind: Xcdr2Primitive::F64,
            pos: 7,
            pad_len: u64::from(u32::MAX),
            bits: (-0.0_f64).to_bits(),
            enc_body_len: 1u64 << 32,
            dims: vec![0x1fff_ffff],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::Boolean,
            pos: 3,
            pad_len: u64::MAX,
            bits: 0,
            enc_body_len: u64::MAX,
            dims: vec![],
            val_bytes: vec![0],
        },
        PrimParams {
            kind: Xcdr2Primitive::Boolean,
            pos: u64::MAX,
            pad_len: u64::MAX - 1,
            bits: 1,
            enc_body_len: 0,
            dims: vec![3],
            val_bytes: vec![0, 1, 1],
        },
        PrimParams {
            kind: Xcdr2Primitive::Boolean,
            pos: u64::MAX - 2,
            pad_len: u64::MAX - 2,
            bits: 2,
            enc_body_len: 12,
            dims: vec![3],
            val_bytes: vec![0, 2, 1],
        },
        PrimParams {
            kind: Xcdr2Primitive::Boolean,
            pos: 8,
            pad_len: u64::MAX - 3,
            bits: 0xff,
            enc_body_len: 13,
            dims: vec![2, 2],
            val_bytes: vec![1, 0, 1, 0xff],
        },
        // Zero dimensions and array overflow boundaries.
        PrimParams {
            kind: Xcdr2Primitive::U8,
            pos: 0,
            pad_len: 0,
            bits: 0,
            enc_body_len: 14,
            dims: vec![0],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::U16,
            pos: 3,
            pad_len: 1,
            bits: 0,
            enc_body_len: 15,
            dims: vec![2, 0, 3],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::U8,
            pos: 2,
            pad_len: 2,
            bits: 42,
            enc_body_len: 16,
            dims: vec![65536, 65536],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::U32,
            pos: u64::from(u32::MAX),
            pad_len: 3,
            bits: 0,
            enc_body_len: 0xffff_fffe,
            dims: vec![0x4000_0000],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::U32,
            pos: u64::from(u32::MAX) - 1,
            pad_len: 0,
            bits: 0xffff_ffff,
            enc_body_len: 0xffff_fffd,
            dims: vec![0x3fff_ffff],
            val_bytes: vec![],
        },
        PrimParams {
            kind: Xcdr2Primitive::U64,
            pos: 1,
            pad_len: 1,
            bits: 1,
            enc_body_len: 0xffff_fffc,
            dims: vec![1, 1, 1],
            val_bytes: vec![1, 2, 3, 4, 5, 6, 7, 8],
        },
        PrimParams {
            kind: Xcdr2Primitive::F32,
            pos: 2,
            pad_len: 2,
            bits: 0x1_0000_0000,
            enc_body_len: 0x1_0000_0001,
            dims: vec![2],
            val_bytes: vec![0; 8],
        },
        PrimParams {
            kind: Xcdr2Primitive::I16,
            pos: 0,
            pad_len: 3,
            bits: 0x8000,
            enc_body_len: 7,
            dims: vec![1],
            val_bytes: vec![0xff, 0x7f],
        },
        PrimParams {
            kind: Xcdr2Primitive::U16,
            pos: u64::MAX,
            pad_len: 4,
            bits: 0xffff,
            enc_body_len: 8,
            dims: vec![1],
            val_bytes: vec![0xff],
        },
        PrimParams {
            kind: Xcdr2Primitive::I64,
            pos: u64::MAX - 1,
            pad_len: 9,
            bits: 1u64 << 63,
            enc_body_len: 9,
            dims: vec![2],
            val_bytes: vec![0; 16],
        },
    ];

    for p in &boundary {
        let id = format!("prim_{:03}", cases.len());
        cases.push(eval_prim_case(id, p));
    }

    while cases.len() < PRIM_VECTORS {
        let kind = rng.pick_primitive();
        let pos = match rng.range_u64(6) {
            0 => rng.range_u64(16),
            1 => u64::from(u32::MAX).wrapping_sub(rng.range_u64(4)),
            2 => u64::MAX.wrapping_sub(rng.range_u64(4)),
            _ => rng.next_u64(),
        };
        let pad_len = match rng.range_u64(5) {
            0 => rng.range_u64(16),
            1 => u64::MAX.wrapping_sub(rng.range_u64(4)),
            _ => rng.next_u64(),
        };
        let bits = match rng.range_u64(7) {
            0 => rng.range_u64(3),
            1 => rng.range_u64(0x102),
            2 => rng.range_u64(0x1_0002),
            3 => u64::from(u32::MAX).saturating_add(rng.range_u64(2)),
            _ => rng.next_u64(),
        };
        let enc_body_len = match rng.range_u64(6) {
            0..=2 => rng.range_u64(80),
            3 => u64::from(u32::MAX).saturating_sub(rng.range_u64(4)),
            4 => (1u64 << 32).saturating_add(rng.range_u64(8)),
            _ => rng.next_u64(),
        };
        let dims = match rng.range_u64(8) {
            0..=2 => vec![],
            3 => vec![u32::try_from(rng.range_u64(4).saturating_add(1)).unwrap_or(1)],
            4 => vec![
                u32::try_from(rng.range_u64(3).saturating_add(1)).unwrap_or(1),
                u32::try_from(rng.range_u64(3).saturating_add(1)).unwrap_or(1),
            ],
            5 => vec![0],
            6 => vec![65536, 65536],
            _ => vec![u32::MAX],
        };
        let field = Xcdr2Field::array(b"f", kind, &dims);
        let val_bytes = match field.size() {
            Some(sz) if sz <= 32 => {
                let len = usize::try_from(sz).unwrap_or(0);
                match rng.range_u64(4) {
                    0 => {
                        let mut v = rng.pick_bytes(len);
                        if kind == Xcdr2Primitive::Boolean {
                            for b in &mut v {
                                *b &= 1;
                            }
                        }
                        v
                    }
                    1 => {
                        let mut v = rng.pick_bytes(len);
                        if kind == Xcdr2Primitive::Boolean
                            && let Some(first) = v.first_mut()
                        {
                            *first = 2;
                        }
                        v
                    }
                    2 => rng.pick_bytes(len.saturating_sub(1)),
                    _ => rng.pick_bytes(len.saturating_add(1)),
                }
            }
            _ => {
                let len = rng.range_usize(4);
                rng.pick_bytes(len)
            }
        };
        let id = format!("prim_{:03}", cases.len());
        cases.push(eval_prim_case(
            id,
            &PrimParams {
                kind,
                pos,
                pad_len,
                bits,
                enc_body_len,
                dims,
                val_bytes,
            },
        ));
    }
    cases
}

/* -------------------------------------------------------------------------- */
/* Category 2: `scalar`                                                       */
/* -------------------------------------------------------------------------- */

struct ScalarParams {
    kind: Xcdr2Primitive,
    raw_bits: u64,
    signed_val: i64,
    unsigned_val: u64,
    dec_bytes: Vec<u8>,
}

fn eval_scalar_case(id: String, p: &ScalarParams) -> Result<DrtCase, String> {
    let input = format!(
        "scalar {id} {} {} {} {} {}",
        prim_code(p.kind),
        p.raw_bits,
        p.signed_val,
        p.unsigned_val,
        fmt_hex(&p.dec_bytes)
    );

    let enc_raw = match p.kind.encode_scalar(p.raw_bits) {
        Ok(enc) => {
            if p.kind.decode_scalar(enc.as_bytes()) != Ok(p.raw_bits) {
                return Err(format!(
                    "scalar {id}: encode_scalar/decode_scalar round-trip failed"
                ));
            }
            format!("ok:{}", fmt_hex(enc.as_bytes()))
        }
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let dec_raw = match p.kind.decode_scalar(&p.dec_bytes) {
        Ok(v) => format!("ok:{v}"),
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let enc_signed = match p.kind.encode_signed(p.signed_val) {
        Ok(enc) => {
            if p.kind.decode_signed(enc.as_bytes()) != Ok(p.signed_val) {
                return Err(format!(
                    "scalar {id}: encode_signed/decode_signed round-trip failed"
                ));
            }
            format!("ok:{}", fmt_hex(enc.as_bytes()))
        }
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let dec_signed = match p.kind.decode_signed(&p.dec_bytes) {
        Ok(v) => format!("ok:{v}"),
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let enc_unsigned = match p.kind.encode_unsigned(p.unsigned_val) {
        Ok(enc) => {
            if p.kind.decode_unsigned(enc.as_bytes()) != Ok(p.unsigned_val) {
                return Err(format!(
                    "scalar {id}: encode_unsigned/decode_unsigned round-trip failed"
                ));
            }
            format!("ok:{}", fmt_hex(enc.as_bytes()))
        }
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let dec_unsigned = match p.kind.decode_unsigned(&p.dec_bytes) {
        Ok(v) => format!("ok:{v}"),
        Err(e) => format!("err:{}", scalar_err_str(e)),
    };

    let rust_verdict = format!(
        "scalar {id} {enc_raw} {dec_raw} {enc_signed} {dec_signed} {enc_unsigned} {dec_unsigned}"
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_scalar_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(SCALAR_VECTORS);
    let boundary: Vec<ScalarParams> = vec![
        // Signed integer boundaries (min, max, min-1, max+1, -1, 0, wrong length).
        ScalarParams {
            kind: Xcdr2Primitive::I8,
            raw_bits: 0x80,
            signed_val: i64::from(i8::MIN),
            unsigned_val: 0,
            dec_bytes: vec![0x80],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I8,
            raw_bits: 0x7f,
            signed_val: i64::from(i8::MAX),
            unsigned_val: 1,
            dec_bytes: vec![0x7f],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I8,
            raw_bits: 0x100,
            signed_val: -129,
            unsigned_val: 256,
            dec_bytes: vec![],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I8,
            raw_bits: 0xff,
            signed_val: 128,
            unsigned_val: 0,
            dec_bytes: vec![0xff, 0x00],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I16,
            raw_bits: 0x8000,
            signed_val: i64::from(i16::MIN),
            unsigned_val: 0,
            dec_bytes: vec![0x00, 0x80],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I16,
            raw_bits: 0x7fff,
            signed_val: i64::from(i16::MAX),
            unsigned_val: 1,
            dec_bytes: vec![0xfe, 0xff],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I16,
            raw_bits: (-1_i64).cast_unsigned(),
            signed_val: -32_769,
            unsigned_val: 0,
            dec_bytes: vec![0x01],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I16,
            raw_bits: 0x1_0000,
            signed_val: 32_768,
            unsigned_val: 0,
            dec_bytes: vec![0x01, 0x02, 0x03],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I32,
            raw_bits: 0x8000_0000,
            signed_val: i64::from(i32::MIN),
            unsigned_val: 0,
            dec_bytes: i32::MIN.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::I32,
            raw_bits: 0x7fff_ffff,
            signed_val: i64::from(i32::MAX),
            unsigned_val: 0,
            dec_bytes: (-1_i32).to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::I32,
            raw_bits: 0x1_0000_0000,
            signed_val: i64::from(i32::MIN) - 1,
            unsigned_val: 0,
            dec_bytes: vec![0, 0, 0],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I32,
            raw_bits: 0,
            signed_val: i64::from(i32::MAX) + 1,
            unsigned_val: 0,
            dec_bytes: vec![0; 5],
        },
        ScalarParams {
            kind: Xcdr2Primitive::I64,
            raw_bits: i64::MIN.cast_unsigned(),
            signed_val: i64::MIN,
            unsigned_val: 0,
            dec_bytes: i64::MIN.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::I64,
            raw_bits: i64::MAX.cast_unsigned(),
            signed_val: i64::MAX,
            unsigned_val: 0,
            dec_bytes: i64::MAX.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::I64,
            raw_bits: u64::MAX,
            signed_val: -1,
            unsigned_val: u64::MAX,
            dec_bytes: (-0x0102_0304_0506_0708_i64).to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::I64,
            raw_bits: 0,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0; 7],
        },
        // Unsigned integer boundaries.
        ScalarParams {
            kind: Xcdr2Primitive::U8,
            raw_bits: 0,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U8,
            raw_bits: 0xff,
            signed_val: -1,
            unsigned_val: 0xff,
            dec_bytes: vec![0xa5],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U8,
            raw_bits: 0x100,
            signed_val: 1,
            unsigned_val: 0x100,
            dec_bytes: vec![],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U16,
            raw_bits: 0xffff,
            signed_val: 0,
            unsigned_val: 0xffff,
            dec_bytes: vec![0x01, 0x02],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U16,
            raw_bits: 0x1_0000,
            signed_val: 0,
            unsigned_val: 0x1_0000,
            dec_bytes: vec![0x01],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U32,
            raw_bits: 0xffff_ffff,
            signed_val: 0,
            unsigned_val: 0xffff_ffff,
            dec_bytes: vec![0x01, 0x02, 0x03, 0x04],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U32,
            raw_bits: 0x1_0000_0000,
            signed_val: 0,
            unsigned_val: 0x1_0000_0000,
            dec_bytes: vec![0; 9],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U64,
            raw_bits: u64::MAX,
            signed_val: 0,
            unsigned_val: u64::MAX,
            dec_bytes: vec![0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08],
        },
        ScalarParams {
            kind: Xcdr2Primitive::U64,
            raw_bits: 0,
            signed_val: -1,
            unsigned_val: 0,
            dec_bytes: vec![0; 9],
        },
        // IEEE 754 F32/F64: +0.0, -0.0, sNaN, negative qNaN, overflow for F32.
        ScalarParams {
            kind: Xcdr2Primitive::F32,
            raw_bits: u64::from(0.0_f32.to_bits()),
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: 0.0_f32.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::F32,
            raw_bits: u64::from((-0.0_f32).to_bits()),
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: (-0.0_f32).to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::F32,
            raw_bits: u64::from(0x7f80_0001_u32),
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: 0xffc0_cafe_u32.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::F32,
            raw_bits: 1u64 << 32,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0; 3],
        },
        ScalarParams {
            kind: Xcdr2Primitive::F64,
            raw_bits: 0.0_f64.to_bits(),
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: (-0.0_f64).to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::F64,
            raw_bits: (-0.0_f64).to_bits(),
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: 0x7ff0_0000_0000_0001_u64.to_le_bytes().to_vec(),
        },
        ScalarParams {
            kind: Xcdr2Primitive::F64,
            raw_bits: 0xfff8_fedc_ba98_7654_u64,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0; 9],
        },
        // Boolean: 0, 1, 2, 255, empty, 2 bytes.
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 0,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0],
        },
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 1,
            signed_val: 1,
            unsigned_val: 1,
            dec_bytes: vec![1],
        },
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 2,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![2],
        },
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 0xff,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0xff],
        },
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 1,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![],
        },
        ScalarParams {
            kind: Xcdr2Primitive::Boolean,
            raw_bits: 0,
            signed_val: 0,
            unsigned_val: 0,
            dec_bytes: vec![0, 1],
        },
    ];

    for p in &boundary {
        let id = format!("scalar_{:03}", cases.len());
        cases.push(eval_scalar_case(id, p)?);
    }

    while cases.len() < SCALAR_VECTORS {
        let kind = rng.pick_primitive();
        let w = usize::try_from(kind.width()).unwrap_or(1);
        let raw_bits = match rng.range_u64(6) {
            0 => rng.range_u64(3),
            1 => rng.range_u64(0x105),
            2 => rng.range_u64(0x1_0005),
            3 => u64::from(u32::MAX).saturating_add(rng.range_u64(3)),
            _ => rng.next_u64(),
        };
        let signed_val = match rng.range_u64(6) {
            0 => i64::try_from(rng.range_u64(300)).unwrap_or(0) - 150,
            1 => i64::try_from(rng.range_u64(70_000)).unwrap_or(0) - 35_000,
            2 => i64::from(i32::MIN).saturating_sub(i64::try_from(rng.range_u64(3)).unwrap_or(0)),
            3 => i64::from(i32::MAX).saturating_add(i64::try_from(rng.range_u64(3)).unwrap_or(0)),
            4 => i64::MIN,
            _ => rng.next_u64().cast_signed(),
        };
        let unsigned_val = match rng.range_u64(5) {
            0 => rng.range_u64(0x105),
            1 => rng.range_u64(0x1_0005),
            2 => u64::from(u32::MAX).saturating_add(rng.range_u64(3)),
            3 => u64::MAX,
            _ => rng.next_u64(),
        };
        let dec_len = match rng.range_u64(6) {
            0..=3 => w,
            4 => w.saturating_sub(1),
            _ => w.saturating_add(1),
        };
        let mut dec_bytes = rng.pick_bytes(dec_len);
        if kind == Xcdr2Primitive::Boolean
            && dec_len == 1
            && rng.next_bool()
            && let Some(slot) = dec_bytes.first_mut()
        {
            *slot &= 1;
        }
        let id = format!("scalar_{:03}", cases.len());
        cases.push(eval_scalar_case(
            id,
            &ScalarParams {
                kind,
                raw_bits,
                signed_val,
                unsigned_val,
                dec_bytes,
            },
        )?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 3: `schema`                                                       */
/* -------------------------------------------------------------------------- */

fn eval_schema_case(id: String, max_size: u64, schema: &[FieldSpec]) -> Result<DrtCase, String> {
    let mut input = format!("schema {id} {max_size}");
    append_schema_tokens(&mut input, schema);

    let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
    let sc_res = SizeClass::new(CodecBounds { max_size }, &fields);
    let wire_res = Xcdr2Wire::new(CodecBounds { max_size }, &fields);

    let rust_verdict = match (sc_res, wire_res) {
        (Ok(sc), Ok(wire)) => {
            if wire.size_class() != sc {
                return Err(format!(
                    "schema {id}: Xcdr2Wire::size_class disagreed with SizeClass"
                ));
            }
            format!("schema {id} ok:{}:{}", sc.body_length(), sc.extent())
        }
        (Err(e1), Err(e2)) => {
            if e1 != e2 {
                return Err(format!(
                    "schema {id}: SizeClass err {e1:?} != Xcdr2Wire err {e2:?}"
                ));
            }
            format!("schema {id} err:{}", setup_err_str(e1))
        }
        _ => {
            return Err(format!(
                "schema {id}: SizeClass::new and Xcdr2Wire::new disagreed"
            ));
        }
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_schema_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(SCHEMA_VECTORS);
    let boundary: Vec<(u64, Vec<FieldSpec>)> = vec![
        // Empty schema boundary: max_size = 7 vs 8.
        (7, vec![]),
        (8, vec![]),
        (u64::MAX, vec![]),
        // Alignment rules: 8-byte scalars align to 4 (not 8).
        (
            20,
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"b", Xcdr2Primitive::U64),
            ],
        ),
        (
            19,
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"b", Xcdr2Primitive::U64),
            ],
        ),
        (
            20,
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U16),
                FieldSpec::scalar(b"b", Xcdr2Primitive::F64),
            ],
        ),
        (
            16,
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"b", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"c", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"d", Xcdr2Primitive::I32),
            ],
        ),
        // Valid defaults: scalar, multi-dim array, Boolean.
        (
            32,
            vec![
                FieldSpec {
                    default_bits: Some(vec![1]),
                    mandatory: true,
                    ..FieldSpec::scalar(b"flag", Xcdr2Primitive::Boolean)
                },
                FieldSpec {
                    default_bits: Some(vec![1, 0, 2, 0, 3, 0, 4, 0]),
                    ..FieldSpec::array(b"mat", Xcdr2Primitive::U16, &[2, 2])
                },
            ],
        ),
        // InvalidDefault: empty default, wrong length, bad Boolean 2, overflow-dim with default.
        (
            64,
            vec![FieldSpec {
                default_bits: Some(vec![]),
                ..FieldSpec::scalar(b"x", Xcdr2Primitive::U8)
            }],
        ),
        (
            64,
            vec![FieldSpec {
                default_bits: Some(vec![1, 2, 3]),
                ..FieldSpec::scalar(b"x", Xcdr2Primitive::U16)
            }],
        ),
        (
            64,
            vec![FieldSpec {
                default_bits: Some(vec![0, 2]),
                ..FieldSpec::array(b"b", Xcdr2Primitive::Boolean, &[2])
            }],
        ),
        // Overflow-dim field WITH default: MemberChecks runs before BodyTooLarge -> InvalidDefault!
        (
            u64::MAX,
            vec![FieldSpec {
                default_bits: Some(vec![0]),
                ..FieldSpec::array(b"big", Xcdr2Primitive::U16, &[0x8000_0000])
            }],
        ),
        // EmptyDimension alone and precedence checks.
        (64, vec![FieldSpec::array(b"z", Xcdr2Primitive::U8, &[0])]),
        (
            64,
            vec![FieldSpec::array(b"z", Xcdr2Primitive::U32, &[2, 0, 4])],
        ),
        // Field 0 has BOTH zero dim and invalid default -> EmptyDimension wins!
        (
            0,
            vec![
                FieldSpec {
                    default_bits: Some(vec![9]),
                    ..FieldSpec::array(b"dup", Xcdr2Primitive::Boolean, &[0])
                },
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U8),
            ],
        ),
        // Field 0 has InvalidDefault, field 1 has EmptyDimension -> member-by-member -> InvalidDefault!
        (
            64,
            vec![
                FieldSpec {
                    default_bits: Some(vec![2]),
                    ..FieldSpec::scalar(b"a", Xcdr2Primitive::Boolean)
                },
                FieldSpec::array(b"b", Xcdr2Primitive::U8, &[0]),
            ],
        ),
        // Field 0 has EmptyDimension, field 1 has InvalidDefault -> EmptyDimension!
        (
            64,
            vec![
                FieldSpec::array(b"a", Xcdr2Primitive::U8, &[0]),
                FieldSpec {
                    default_bits: Some(vec![2]),
                    ..FieldSpec::scalar(b"b", Xcdr2Primitive::Boolean)
                },
            ],
        ),
        // BodyTooLarge: single field == 2^32, cumulative == 2^32, precedence over ExceedsBound & DuplicateName.
        (
            u64::MAX,
            vec![FieldSpec::array(b"a", Xcdr2Primitive::U16, &[0x8000_0000])],
        ),
        (
            0,
            vec![
                FieldSpec::array(b"dup", Xcdr2Primitive::U8, &[0xffff_fffe]),
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U16),
            ],
        ),
        // Alignment gap pushes cumulative body over 2^32: U8[0xffff_fffd] + U32 (gap=3, size=4 -> 2^32+4).
        (
            u64::MAX,
            vec![
                FieldSpec::array(b"a", Xcdr2Primitive::U8, &[0xffff_fffd]),
                FieldSpec::scalar(b"b", Xcdr2Primitive::U32),
            ],
        ),
        // Largest legal body: U8[0xffff_ffff] -> body=4294967295, pad=1, extent=4294967304.
        (
            4_294_967_304,
            vec![FieldSpec::array(b"max", Xcdr2Primitive::U8, &[u32::MAX])],
        ),
        (
            4_294_967_303,
            vec![FieldSpec::array(b"max", Xcdr2Primitive::U8, &[u32::MAX])],
        ),
        // ExceedsBound before DuplicateName!
        (
            11,
            vec![
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U16),
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U16),
            ],
        ),
        // DuplicateName: ASCII, empty labels, non-ASCII labels.
        (
            64,
            vec![
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"other", Xcdr2Primitive::U16),
                FieldSpec::scalar(b"dup", Xcdr2Primitive::U32),
            ],
        ),
        (
            64,
            vec![
                FieldSpec::scalar(b"", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"", Xcdr2Primitive::Boolean),
            ],
        ),
        (
            64,
            vec![
                FieldSpec::scalar(&[0x00, 0xff], Xcdr2Primitive::I8),
                FieldSpec::scalar(&[0x00, 0xfe], Xcdr2Primitive::I8),
                FieldSpec::scalar(&[0x00, 0xff], Xcdr2Primitive::I8),
            ],
        ),
        // Non-ASCII distinct labels are accepted.
        (
            64,
            vec![
                FieldSpec::scalar(&[0x00, 0xff], Xcdr2Primitive::I8),
                FieldSpec::scalar(&[0x00, 0xfe], Xcdr2Primitive::I8),
                FieldSpec::scalar(b"", Xcdr2Primitive::U16),
            ],
        ),
    ];

    for (max_size, schema) in &boundary {
        let id = format!("schema_{:03}", cases.len());
        cases.push(eval_schema_case(id, *max_size, schema)?);
    }

    while cases.len() < SCHEMA_VECTORS {
        let n = rng.range_usize(7);
        let mut schema = Vec::with_capacity(n);
        for i in 0..n {
            let label = match rng.range_u64(8) {
                0 => b"dup".to_vec(),
                1 => Vec::new(),
                2 => vec![0x00, u8::try_from(i).unwrap_or(0), 0xff],
                _ => format!("m{i}").into_bytes(),
            };
            let kind = rng.pick_primitive();
            let dims = match rng.range_u64(10) {
                0..=4 => vec![],
                5 => vec![u32::try_from(rng.range_u64(4).saturating_add(1)).unwrap_or(1)],
                6 => vec![
                    u32::try_from(rng.range_u64(3).saturating_add(1)).unwrap_or(1),
                    u32::try_from(rng.range_u64(2).saturating_add(1)).unwrap_or(1),
                ],
                7 => vec![0],
                8 => vec![0x8000_0000],
                _ => vec![2, 0],
            };
            let mut spec = FieldSpec {
                label,
                kind,
                dimensions: dims,
                mandatory: rng.next_bool(),
                default_bits: None,
            };
            match rng.range_u64(5) {
                0 => {
                    if let Ok(v) = rng.pick_valid_value(&spec) {
                        spec.default_bits = Some(v);
                    }
                }
                1 => {
                    // Deliberately invalid default.
                    if let Ok(mut v) = rng.pick_valid_value(&spec) {
                        if kind == Xcdr2Primitive::Boolean
                            && let Some(first) = v.first_mut()
                        {
                            *first = 2;
                        } else {
                            v.push(0);
                        }
                        spec.default_bits = Some(v);
                    } else {
                        spec.default_bits = Some(vec![0]);
                    }
                }
                _ => {}
            }
            schema.push(spec);
        }
        let max_size = match rng.range_u64(5) {
            0 => rng.range_u64(16),
            1 => rng.range_u64(64),
            2 => 1024,
            3 => 4_294_967_304,
            _ => u64::MAX,
        };
        let id = format!("schema_{:03}", cases.len());
        cases.push(eval_schema_case(id, max_size, &schema)?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 4: `rt` (encode + decode round-trip)                              */
/* -------------------------------------------------------------------------- */

fn eval_rt_case(
    id: String,
    max_size: u64,
    out_cap: usize,
    schema: &[FieldSpec],
    vals: &[Vec<u8>],
) -> Result<DrtCase, String> {
    let mut input = format!("rt {id} {max_size} {out_cap}");
    append_schema_tokens(&mut input, schema);
    append_value_tokens(&mut input, vals);

    let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
    let wire = Xcdr2Wire::new(CodecBounds { max_size }, &fields)
        .map_err(|e| format!("rt {id}: expected valid schema, got {e:?}"))?;
    let val_slices: Vec<&[u8]> = vals.iter().map(Vec::as_slice).collect();

    let mut out = vec![0xA5u8; out_cap];
    let rust_verdict = match wire.encoder().encode_into(&val_slices, &mut out) {
        Err(e) => {
            if !out.iter().all(|&b| b == 0xA5) {
                return Err(format!(
                    "rt {id}: encode_into mutated buffer on error {e:?}"
                ));
            }
            format!(
                "rt {id} err:{}:{}",
                xcdr2_err_tag(e),
                e.to_status_code().raw_code()
            )
        }
        Ok(used) => {
            let (frame, tail) = out
                .split_at_checked(used)
                .ok_or_else(|| format!("rt {id}: used={used} exceeded out_cap={out_cap}"))?;
            if !tail.iter().all(|&b| b == 0xA5) {
                return Err(format!(
                    "rt {id}: encode_into clobbered trailing sentinel bytes"
                ));
            }
            let body = wire
                .decoder()
                .decode(frame)
                .map_err(|e| format!("rt {id}: decode failed on freshly encoded frame: {e:?}"))?;
            let mut iter = body.members();
            let mut extracted: Vec<&[u8]> = Vec::with_capacity(fields.len());
            for idx in 0..fields.len() {
                if iter.remaining() != fields.len().saturating_sub(idx) {
                    return Err(format!("rt {id}: MemberViews::remaining mismatch at {idx}"));
                }
                let by_iter = iter
                    .next_member()
                    .ok_or_else(|| format!("rt {id}: missing iterator member {idx}"))?;
                let by_idx = body
                    .member(idx)
                    .ok_or_else(|| format!("rt {id}: missing indexed member {idx}"))?;
                if by_iter != by_idx {
                    return Err(format!(
                        "rt {id}: member({idx}) disagreed with next_member()"
                    ));
                }
                extracted.push(by_iter);
            }
            if iter.remaining() != 0
                || iter.next_member().is_some()
                || body.member(fields.len()).is_some()
            {
                return Err(format!("rt {id}: extra members returned past schema end"));
            }
            format!(
                "rt {id} ok:{used}:{}:{}:{}",
                fmt_hex(frame),
                fmt_hex(body.as_bytes()),
                fmt_val_slices(&extracted)
            )
        }
    };

    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_rt_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(RT_VECTORS);

    // 1. Empty schema: exact fit, oversized, short, wrong value count.
    for (out_cap, vals) in [
        (8usize, vec![]),
        (12, vec![]),
        (7, vec![]),
        (0, vec![]),
        (16, vec![vec![0]]),
    ] {
        let id = format!("rt_{:03}", cases.len());
        cases.push(eval_rt_case(id, 64, out_cap, &[], &vals)?);
    }

    // 2. Trailing padding 0, 1, 2, 3 bytes.
    let pad_schemas: [(Vec<FieldSpec>, Vec<Vec<u8>>); 4] = [
        // body=4 (pad=0)
        (
            vec![FieldSpec::scalar(b"a", Xcdr2Primitive::U32)],
            vec![vec![0x11, 0x22, 0x33, 0x44]],
        ),
        // body=1 (pad=3)
        (
            vec![FieldSpec::scalar(b"a", Xcdr2Primitive::U8)],
            vec![vec![0xab]],
        ),
        // body=2 (pad=2)
        (
            vec![FieldSpec::scalar(b"a", Xcdr2Primitive::U16)],
            vec![vec![0x34, 0x12]],
        ),
        // body=3 (pad=1)
        (
            vec![FieldSpec::array(b"a", Xcdr2Primitive::U8, &[3])],
            vec![vec![0x01, 0x02, 0x03]],
        ),
    ];
    for (schema, vals) in &pad_schemas {
        let id = format!("rt_{:03}", cases.len());
        cases.push(eval_rt_case(id, 64, 32, schema, vals)?);
    }

    // 3. Internal alignment gaps 1, 2, 3 bytes (including 8-byte aligned to 4).
    let gap_schemas: [(Vec<FieldSpec>, Vec<Vec<u8>>); 4] = [
        // gap=1: Boolean -> I16
        (
            vec![
                FieldSpec::scalar(b"on", Xcdr2Primitive::Boolean),
                FieldSpec::scalar(b"v", Xcdr2Primitive::I16),
            ],
            vec![vec![1], vec![0xfe, 0xff]],
        ),
        // gap=2: U16 -> U64
        (
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U16),
                FieldSpec::scalar(b"b", Xcdr2Primitive::U64),
            ],
            vec![vec![0xaa, 0xbb], vec![1, 2, 3, 4, 5, 6, 7, 8]],
        ),
        // gap=3: U8 -> F64
        (
            vec![
                FieldSpec::scalar(b"a", Xcdr2Primitive::U8),
                FieldSpec::scalar(b"b", Xcdr2Primitive::F64),
            ],
            vec![vec![0x5a], (-0.0_f64).to_le_bytes().to_vec()],
        ),
        // multi-dim Boolean array + I32
        (
            vec![
                FieldSpec::array(b"flags", Xcdr2Primitive::Boolean, &[2, 2]),
                FieldSpec::scalar(b"x", Xcdr2Primitive::I32),
            ],
            vec![vec![0, 1, 1, 0], (-42_i32).to_le_bytes().to_vec()],
        ),
    ];
    for (schema, vals) in &gap_schemas {
        let id = format!("rt_{:03}", cases.len());
        cases.push(eval_rt_case(id, 64, 32, schema, vals)?);
    }

    // 4. All 11 primitives in one schema.
    let all_eleven: Vec<FieldSpec> = ALL_PRIMITIVES
        .iter()
        .enumerate()
        .map(|(i, &k)| FieldSpec::scalar(format!("k{i}").as_bytes(), k))
        .collect();
    let all_eleven_vals: Vec<Vec<u8>> = vec![
        i8::MIN.to_le_bytes().to_vec(),
        vec![0xa5],
        i16::MIN.to_le_bytes().to_vec(),
        0x0201_u16.to_le_bytes().to_vec(),
        i32::MIN.to_le_bytes().to_vec(),
        0x0403_0201_u32.to_le_bytes().to_vec(),
        i64::MIN.to_le_bytes().to_vec(),
        0x0807_0605_0403_0201_u64.to_le_bytes().to_vec(),
        (-0.0_f32).to_le_bytes().to_vec(),
        0xfff8_fedc_ba98_7654_u64.to_le_bytes().to_vec(),
        vec![1],
    ];
    let id = format!("rt_{:03}", cases.len());
    cases.push(eval_rt_case(id, 128, 128, &all_eleven, &all_eleven_vals)?);

    // 5. Encoder refusal precedence & exact invalid index.
    let two_field = vec![
        FieldSpec::scalar(b"flag", Xcdr2Primitive::Boolean),
        FieldSpec::scalar(b"val", Xcdr2Primitive::U16),
    ];
    let refusal_cases: [(usize, Vec<Vec<u8>>); 8] = [
        // ValueCount wins over OutputTooSmall.
        (0, vec![]),
        (0, vec![vec![2]]),
        (0, vec![vec![1], vec![0, 0], vec![0]]),
        // InvalidValue{0} wins over InvalidValue{1} and OutputTooSmall.
        (0, vec![vec![2], vec![0]]),
        (16, vec![vec![], vec![0, 0]]),
        // InvalidValue{1} when member 0 is valid.
        (0, vec![vec![1], vec![0, 0, 0]]),
        // OutputTooSmall at extent - 1 (extent = 12).
        (11, vec![vec![1], vec![0x34, 0x12]]),
        // Exact fit at extent = 12.
        (12, vec![vec![1], vec![0x34, 0x12]]),
    ];
    for (out_cap, vals) in refusal_cases {
        let id = format!("rt_{:03}", cases.len());
        cases.push(eval_rt_case(id, 64, out_cap, &two_field, &vals)?);
    }

    while cases.len() < RT_VECTORS {
        let schema = rng.pick_valid_schema(6, true);
        let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
        let sc = SizeClass::new(CodecBounds { max_size: 256 }, &fields)
            .map_err(|e| format!("rt random schema unexpected setup error: {e:?}"))?;
        let extent = usize::try_from(sc.extent()).unwrap_or(256);

        let mut vals = Vec::with_capacity(schema.len());
        for spec in &schema {
            vals.push(rng.pick_valid_value(spec)?);
        }

        let out_cap = match rng.range_u64(10) {
            0 => {
                // Inject ValueCount mismatch.
                if vals.is_empty() || rng.next_bool() {
                    vals.push(vec![0]);
                } else {
                    let _ = vals.pop();
                }
                extent.saturating_add(4)
            }
            1..=2 if !vals.is_empty() => {
                // Inject InvalidValue at a random index.
                let bad_idx = rng.range_usize(vals.len());
                if let (Some(spec), Some(slot)) = (schema.get(bad_idx), vals.get_mut(bad_idx)) {
                    if spec.kind == Xcdr2Primitive::Boolean && rng.next_bool() {
                        if let Some(b) = slot.first_mut() {
                            *b = 2;
                        }
                    } else if rng.next_bool() {
                        slot.push(0);
                    } else {
                        let _ = slot.pop();
                    }
                }
                extent.saturating_add(4)
            }
            3 => extent.saturating_sub(1),
            4 => extent,
            _ => extent.saturating_add(rng.range_usize(12)),
        };

        let id = format!("rt_{:03}", cases.len());
        cases.push(eval_rt_case(id, 256, out_cap, &schema, &vals)?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 5: `decode` (adversarial / malformed / canonical frames)          */
/* -------------------------------------------------------------------------- */

fn encode_valid_frame(
    max_size: u64,
    schema: &[FieldSpec],
    vals: &[Vec<u8>],
) -> Result<Vec<u8>, String> {
    let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
    let wire = Xcdr2Wire::new(CodecBounds { max_size }, &fields)
        .map_err(|e| format!("encode_valid_frame setup failed: {e:?}"))?;
    let extent = usize::try_from(wire.size_class().extent())
        .map_err(|_| "extent overflow usize".to_owned())?;
    let val_slices: Vec<&[u8]> = vals.iter().map(Vec::as_slice).collect();
    let mut buf = vec![0u8; extent];
    let used = wire
        .encoder()
        .encode_into(&val_slices, &mut buf)
        .map_err(|e| format!("encode_valid_frame encode failed: {e:?}"))?;
    buf.truncate(used);
    Ok(buf)
}

fn eval_decode_case(
    id: String,
    max_size: u64,
    schema: &[FieldSpec],
    frame: &[u8],
) -> Result<DrtCase, String> {
    let mut input = format!("decode {id} {max_size}");
    append_schema_tokens(&mut input, schema);
    let _ = write!(input, " {}", fmt_hex(frame));

    let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
    let wire = Xcdr2Wire::new(CodecBounds { max_size }, &fields)
        .map_err(|e| format!("decode {id}: expected valid schema, got {e:?}"))?;

    let rust_verdict = match wire.decoder().decode(frame) {
        Err(e) => format!(
            "decode {id} err:{}:{}",
            xcdr2_err_tag(e),
            e.to_status_code().raw_code()
        ),
        Ok(body) => {
            let mut extracted: Vec<&[u8]> = Vec::with_capacity(fields.len());
            for (idx, m) in body.members().enumerate() {
                if body.member(idx) != Some(m) {
                    return Err(format!(
                        "decode {id}: member({idx}) disagreed with members()"
                    ));
                }
                extracted.push(m);
            }
            if extracted.len() != fields.len() || body.member(fields.len()).is_some() {
                return Err(format!("decode {id}: extracted member count mismatch"));
            }
            format!(
                "decode {id} ok:{}:{}",
                fmt_hex(body.as_bytes()),
                fmt_val_slices(&extracted)
            )
        }
    };

    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_decode_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(DECODE_VECTORS);

    // Schema with gap=1 (after bool0), gap=3 (after u8), bool array, and trailer pad=2.
    // Offsets:
    //   f0 (Boolean): body [0..1) -> frame [8..9)
    //   gap 1:        body [1..2) -> frame [9..10)
    //   f1 (U16):     body [2..4) -> frame [10..12)
    //   f2 (U8):      body [4..5) -> frame [12..13)
    //   gap 3:        body [5..8) -> frame [13..16)
    //   f3 (U32):     body [8..12) -> frame [16..20)
    //   f4 (Bool[2]): body [12..14) -> frame [20..22)
    //   body_len = 14, trailer pad = 2 -> frame [22..24), extent = 24.
    let rich_schema = vec![
        FieldSpec::scalar(b"b0", Xcdr2Primitive::Boolean),
        FieldSpec::scalar(b"u16", Xcdr2Primitive::U16),
        FieldSpec::scalar(b"u8", Xcdr2Primitive::U8),
        FieldSpec::scalar(b"u32", Xcdr2Primitive::U32),
        FieldSpec::array(b"barr", Xcdr2Primitive::Boolean, &[2]),
    ];
    let rich_vals = vec![
        vec![1],
        vec![0x34, 0x12],
        vec![0x77],
        vec![0x01, 0x02, 0x03, 0x04],
        vec![0, 1],
    ];
    let valid_rich = encode_valid_frame(64, &rich_schema, &rich_vals)?;

    // 1. Valid frames (empty schema + rich schema).
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &[],
        &[0, 9, 0, 0, 0, 0, 0, 0],
    )?);
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &rich_schema,
        &valid_rich,
    )?);

    // 2. Truncated: lengths 0..=7, including garbage bytes to verify Truncated wins over Encapsulation.
    for cut in 0..8usize {
        let slice = valid_rich.get(..cut).unwrap_or(&[]);
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            slice,
        )?);
    }
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &rich_schema,
        &[0xff; 7],
    )?);

    // 3. Encapsulation: bad magic (byte 0, byte 1) AND non-canonical option bytes (byte 2 != 0, byte 3 >= 4).
    let encap_mutations: [(usize, u8); 9] = [
        (0, 1),
        (0, 0xff),
        (1, 8),
        (1, 0x0a),
        (2, 1),
        (2, 0xff),
        (3, 4), // 4 % 4 == 0, non-canonical upper bits!
        (3, 6), // 6 % 4 == 2 (matches pad=2!), non-canonical upper bits!
        (3, 0xfe),
    ];
    for (pos, val) in encap_mutations {
        let mut f = valid_rich.clone();
        if let Some(slot) = f.get_mut(pos) {
            *slot = val;
        }
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            &f,
        )?);
    }

    // 4. LengthMismatch: truncated after header, extra byte, wrong opt3, huge DHEADER 0xFFFF_FFFF.
    let mut f_short = valid_rich.clone();
    let _ = f_short.pop();
    let mut f_long = valid_rich.clone();
    f_long.push(0);
    let mut f_bad_opt3 = valid_rich.clone();
    if let Some(slot) = f_bad_opt3.get_mut(3) {
        *slot = 1; // expected 8 + 14 + 1 = 23 != 24
    }
    let f_huge_dheader = [0, 9, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0];
    for frm in [
        f_short.as_slice(),
        f_long.as_slice(),
        f_bad_opt3.as_slice(),
        &f_huge_dheader,
    ] {
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            frm,
        )?);
    }

    // 5. Misaligned: len == 8 + d + opt3 holds with canonical opt3 < 4, but len % 4 != 0.
    let misaligned_frames: [&[u8]; 4] = [
        &[0, 9, 0, 0, 1, 0, 0, 0, 0],       // len=9
        &[0, 9, 0, 1, 1, 0, 0, 0, 0, 0],    // len=10
        &[0, 9, 0, 2, 1, 0, 0, 0, 0, 0, 0], // len=11
        &[0, 9, 0, 1, 2, 0, 0, 0, 0, 0, 0], // len=11
    ];
    for frm in misaligned_frames {
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            frm,
        )?);
    }

    // 6. UnknownWriter: valid 4-byte-aligned frames with wrong DHEADER.
    let unknown_frames: [&[u8]; 3] = [
        &[0, 9, 0, 0, 0, 0, 0, 0],                      // d=0 for non-empty schema
        &[0, 9, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0],          // d=4 != 14
        &[0, 9, 0, 3, 1, 0, 0, 0, 2, 0xff, 0xff, 0xff], // d=1 != 14, UnknownWriter wins over NonZeroPadding/InvalidBoolean!
    ];
    for frm in unknown_frames {
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            frm,
        )?);
    }
    // Empty schema with d=4 -> UnknownWriter.
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &[],
        &[0, 9, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    )?);

    // 7. NonZeroPadding: trailing pad bytes (frame[22], frame[23]) and internal gap bytes (frame[9], frame[13..16]).
    for pos in [22usize, 23, 9, 13, 14, 15] {
        let mut f = valid_rich.clone();
        if let Some(slot) = f.get_mut(pos) {
            *slot = if pos % 2 == 0 { 0x01 } else { 0xff };
        }
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            &f,
        )?);
    }

    // 8. InvalidBoolean: scalar bool (frame[8]) and array bool (frame[20], frame[21]).
    for (pos, val) in [(8usize, 2u8), (8, 0x80), (20, 2), (21, 0xff)] {
        let mut f = valid_rich.clone();
        if let Some(slot) = f.get_mut(pos) {
            *slot = val;
        }
        cases.push(eval_decode_case(
            format!("decode_{:03}", cases.len()),
            64,
            &rich_schema,
            &f,
        )?);
    }

    // 9. Scan precedence:
    //    - Nonzero trailer + invalid bool -> NonZeroPadding (trailer checked before body scan).
    let mut f_trail_and_bool = valid_rich.clone();
    if let Some(slot) = f_trail_and_bool.get_mut(22) {
        *slot = 1;
    }
    if let Some(slot) = f_trail_and_bool.get_mut(8) {
        *slot = 2;
    }
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &rich_schema,
        &f_trail_and_bool,
    )?);

    //    - Member 0 invalid bool + Member 1 nonzero gap -> InvalidBoolean (member-by-member!).
    let mut f_bool0_gap1 = valid_rich.clone();
    if let Some(slot) = f_bool0_gap1.get_mut(8) {
        *slot = 2;
    }
    if let Some(slot) = f_bool0_gap1.get_mut(9) {
        *slot = 1;
    }
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &rich_schema,
        &f_bool0_gap1,
    )?);

    //    - Member 3 nonzero gap + Member 4 invalid bool -> NonZeroPadding (earlier member wins!).
    let mut f_gap3_bool4 = valid_rich.clone();
    if let Some(slot) = f_gap3_bool4.get_mut(14) {
        *slot = 0x55;
    }
    if let Some(slot) = f_gap3_bool4.get_mut(20) {
        *slot = 2;
    }
    cases.push(eval_decode_case(
        format!("decode_{:03}", cases.len()),
        64,
        &rich_schema,
        &f_gap3_bool4,
    )?);

    // 10. Randomized valid + adversarial mutated frames.
    while cases.len() < DECODE_VECTORS {
        let schema = rng.pick_valid_schema(6, true);
        let mut vals = Vec::with_capacity(schema.len());
        for spec in &schema {
            vals.push(rng.pick_valid_value(spec)?);
        }
        let mut frame = encode_valid_frame(256, &schema, &vals)?;

        match rng.range_u64(10) {
            0..=2 => {
                // Keep valid frame as-is.
            }
            3 => {
                // Truncate randomly to 0..frame.len().
                let cut = rng.range_usize(frame.len());
                frame.truncate(cut);
            }
            4 => {
                // Corrupt encapsulation header / canonical options.
                let idx = rng.range_usize(4);
                if let Some(slot) = frame.get_mut(idx) {
                    *slot = match idx {
                        3 => 4u8.saturating_add(u8::try_from(rng.range_u64(250)).unwrap_or(0)),
                        _ => slot.wrapping_add(1),
                    };
                }
            }
            5 => {
                // Append or drop bytes -> LengthMismatch.
                if rng.next_bool() {
                    frame.push(0);
                } else if frame.len() > 8 {
                    let _ = frame.pop();
                } else {
                    frame.extend_from_slice(&[0, 0, 0, 0]);
                }
            }
            6 => {
                // Misaligned canonical frame: len = 8 + d + opt3 with len % 4 != 0.
                let d = rng.range_u64(5).saturating_add(1);
                let opt3 = ((d % 4) + 1) % 4;
                // Choose opt3 so (8 + d + opt3) % 4 != 0.
                let eff_opt3 = if (8 + d + opt3).is_multiple_of(4) {
                    (opt3 + 1) % 4
                } else {
                    opt3
                };
                let total = usize::try_from(8 + d + eff_opt3).unwrap_or(9);
                let d32 = u32::try_from(d).unwrap_or(1).to_le_bytes();
                frame = vec![0u8; total];
                if let Some(hdr) = frame.get_mut(..8) {
                    hdr.copy_from_slice(&[
                        0,
                        9,
                        0,
                        u8::try_from(eff_opt3).unwrap_or(0),
                        d32[0],
                        d32[1],
                        d32[2],
                        d32[3],
                    ]);
                }
            }
            7 => {
                // UnknownWriter: valid aligned frame with different body length.
                let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
                let cur_body = SizeClass::new(CodecBounds { max_size: 256 }, &fields)
                    .map(|sc| sc.body_length())
                    .unwrap_or(0);
                let alt_body = if cur_body == 4 { 0u64 } else { 4u64 };
                let pad = padding(alt_body);
                let total = usize::try_from(8 + alt_body + pad).unwrap_or(8);
                let d32 = u32::try_from(alt_body).unwrap_or(0).to_le_bytes();
                frame = vec![0u8; total];
                if let Some(hdr) = frame.get_mut(..8) {
                    hdr.copy_from_slice(&[
                        0,
                        9,
                        0,
                        u8::try_from(pad).unwrap_or(0),
                        d32[0],
                        d32[1],
                        d32[2],
                        d32[3],
                    ]);
                }
            }
            8 => {
                // Flip a random byte inside body/trailer (may hit gap, trailer, bool, or non-bool data).
                if frame.len() > 8 {
                    let off = 8 + rng.range_usize(frame.len() - 8);
                    if let Some(slot) = frame.get_mut(off) {
                        *slot = slot.wrapping_add(2);
                    }
                }
            }
            _ => {
                // Targeted flip of a trailing pad byte if present, else flip byte 8.
                let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
                let body_len = SizeClass::new(CodecBounds { max_size: 256 }, &fields)
                    .map(|sc| usize::try_from(sc.body_length()).unwrap_or(0))
                    .unwrap_or(0);
                let trail_start = 8 + body_len;
                if trail_start < frame.len() {
                    if let Some(slot) = frame.get_mut(trail_start) {
                        *slot = 0x55;
                    }
                } else if let Some(slot) = frame.get_mut(8) {
                    *slot = 2;
                }
            }
        }

        let id = format!("decode_{:03}", cases.len());
        cases.push(eval_decode_case(id, 256, &schema, &frame)?);
    }
    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 6: `codec` (`Xcdr2Codec` / `up_core::WireCodec` framing)          */
/* -------------------------------------------------------------------------- */

struct CodecParams {
    max_size: u64,
    cap_sel: usize, // must be 0, 8, or 32
    fmt_id: u16,
    out_cap: usize,
    schema: Vec<FieldSpec>,
    vals: Vec<Vec<u8>>,
    rx_frame: Vec<u8>,
}

fn eval_codec_with_cap<const MAX_BODY: usize>(
    id: &str,
    p: &CodecParams,
    wire: Xcdr2Wire<'_>,
) -> Result<String, String> {
    let codec = match Xcdr2Codec::<MAX_BODY>::new(wire, WireFormatId(p.fmt_id)) {
        Err(code) => {
            return Ok(format!("codec {id} setup_err:{}", code.raw_code()));
        }
        Ok(c) => c,
    };

    if codec.wire_format() != WireFormatId(p.fmt_id)
        || codec.format() != WireFormatId(p.fmt_id)
        || codec.wire() != wire
    {
        return Err(format!("codec {id}: Xcdr2Codec accessor mismatch"));
    }

    let val_slices: Vec<&[u8]> = p.vals.iter().map(Vec::as_slice).collect();
    let mut msg = Xcdr2BodyBuf::<MAX_BODY>::new();
    let sentinel_before = msg.clone();

    let pack_enc_str = match codec.pack(&val_slices, &mut msg) {
        Err(e) => {
            if msg != sentinel_before {
                return Err(format!(
                    "codec {id}: pack mutated body buffer on error {e:?}"
                ));
            }
            format!(
                "pack_err:{}:{}",
                xcdr2_err_tag(e),
                e.to_status_code().raw_code()
            )
        }
        Ok(()) => {
            let view = codec
                .view(&msg)
                .map_err(|e| format!("codec {id}: view failed after pack: {e:?}"))?;
            let viewed: Vec<&[u8]> = view.members().collect();
            if viewed != val_slices {
                return Err(format!(
                    "codec {id}: view members disagreed with packed values"
                ));
            }
            let mut out = vec![0xAAu8; p.out_cap];
            match encode_framed(&codec, &NoEnvelope, &msg, &mut out) {
                Err(code) => {
                    if !out.iter().all(|&b| b == 0) {
                        return Err(format!(
                            "codec {id}: encode_framed failed to zero-wipe output on error {code:?}"
                        ));
                    }
                    format!("enc_err:{}", code.raw_code())
                }
                Ok(written) => {
                    let (frame, tail) = out
                        .split_at_checked(written)
                        .ok_or_else(|| format!("codec {id}: written={written} > out_cap"))?;
                    if !tail.iter().all(|&b| b == 0) {
                        return Err(format!(
                            "codec {id}: encode_framed failed to zero-wipe trailing bytes"
                        ));
                    }
                    let mut direct = vec![0u8; written];
                    let direct_len = wire
                        .encoder()
                        .encode_into(&val_slices, &mut direct)
                        .map_err(|e| format!("codec {id}: direct encode failed: {e:?}"))?;
                    if direct_len != written || direct.as_slice() != frame {
                        return Err(format!(
                            "codec {id}: encode_framed bytes disagreed with direct encode_into"
                        ));
                    }
                    format!("enc_ok:{written}:{}", fmt_hex(frame))
                }
            }
        }
    };

    // Exercise `encode_framed` on a freshly cleared empty `Xcdr2BodyBuf::new()`.
    let empty_buf = Xcdr2BodyBuf::<MAX_BODY>::default();
    let mut empty_out = vec![0x5Au8; p.out_cap];
    let empty_enc_str = match encode_framed(&codec, &NoEnvelope, &empty_buf, &mut empty_out) {
        Ok(n) => format!("ok:{n}"),
        Err(code) => {
            if !empty_out.iter().all(|&b| b == 0) {
                return Err(format!(
                    "codec {id}: empty encode_framed did not wipe buffer on error {code:?}"
                ));
            }
            format!("err:{}", code.raw_code())
        }
    };

    // Exercise `decode_framed` on `rx_frame`, verifying fail-closed preservation of `rx_buf`.
    let mut rx_buf = msg.clone();
    let saved_rx = rx_buf.clone();
    let dec_str = match decode_framed(&codec, &NoEnvelope, &p.rx_frame, &mut rx_buf) {
        Err(code) => {
            if rx_buf != saved_rx {
                return Err(format!(
                    "codec {id}: decode_framed mutated destination on error {code:?}"
                ));
            }
            if code == UStatusCode::OK {
                return Err(format!("codec {id}: decode_framed returned OK as error"));
            }
            format!("dec_err:{}", code.raw_code())
        }
        Ok(()) => {
            let view = codec
                .view(&rx_buf)
                .map_err(|e| format!("codec {id}: view failed after decode_framed: {e:?}"))?;
            let extracted: Vec<&[u8]> = view.members().collect();
            let res = format!(
                "dec_ok:{}:{}",
                fmt_hex(rx_buf.as_bytes()),
                fmt_val_slices(&extracted)
            );
            rx_buf.clear();
            if !rx_buf.is_empty() || !rx_buf.as_bytes().is_empty() {
                return Err(format!("codec {id}: clear() failed to reset Xcdr2BodyBuf"));
            }
            res
        }
    };

    Ok(format!(
        "codec {id} ok:{} {pack_enc_str} {empty_enc_str} {dec_str}",
        p.fmt_id
    ))
}

fn eval_codec_case(id: String, p: &CodecParams) -> Result<DrtCase, String> {
    let mut input = format!(
        "codec {id} {} {} {} {}",
        p.max_size, p.cap_sel, p.fmt_id, p.out_cap
    );
    append_schema_tokens(&mut input, &p.schema);
    append_value_tokens(&mut input, &p.vals);
    let _ = write!(input, " {}", fmt_hex(&p.rx_frame));

    let fields: Vec<Xcdr2Field<'_>> = p.schema.iter().map(FieldSpec::as_field).collect();
    let wire = Xcdr2Wire::new(
        CodecBounds {
            max_size: p.max_size,
        },
        &fields,
    )
    .map_err(|e| format!("codec {id}: expected valid schema, got {e:?}"))?;

    let rust_verdict = match p.cap_sel {
        0 => eval_codec_with_cap::<0>(&id, p, wire)?,
        8 => eval_codec_with_cap::<8>(&id, p, wire)?,
        32 => eval_codec_with_cap::<32>(&id, p, wire)?,
        other => return Err(format!("codec {id}: unsupported cap_sel {other}")),
    };

    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_codec_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(CODEC_VECTORS);

    let status_schema = vec![
        FieldSpec::scalar(b"ready", Xcdr2Primitive::Boolean),
        FieldSpec::scalar(b"torque", Xcdr2Primitive::I16),
        FieldSpec::array(b"wheel", Xcdr2Primitive::U16, &[2]),
    ];
    let status_vals = vec![
        vec![1],
        (-300_i16).to_le_bytes().to_vec(),
        vec![10, 0, 11, 0],
    ];
    let valid_status_frame = encode_valid_frame(64, &status_schema, &status_vals)?;

    // 1. Private-use format ID boundaries (0x0000, 0x0001, 0xEFFF, 0xF000, 0xF001, 0xFFFE, 0xFFFF).
    for fmt_id in [
        0x0000u16,
        0x0001,
        0xefff,
        XCDR2_FORMAT_ID_MIN,
        0xf001,
        XCDR2_FORMAT_ID_MAX,
        0xffff,
    ] {
        let id = format!("codec_{:03}", cases.len());
        cases.push(eval_codec_case(
            id,
            &CodecParams {
                max_size: 64,
                cap_sel: 8,
                fmt_id,
                out_cap: 32,
                schema: status_schema.clone(),
                vals: status_vals.clone(),
                rx_frame: valid_status_frame.clone(),
            },
        )?);
    }

    // 2. Capacity boundaries & setup error precedence (bad fmt_id beats body_len > MAX_BODY).
    let nine_byte_schema = vec![
        FieldSpec::scalar(b"a", Xcdr2Primitive::U64),
        FieldSpec::scalar(b"b", Xcdr2Primitive::U8),
    ];
    let nine_byte_vals = vec![vec![1; 8], vec![9]];
    let valid_nine_frame = encode_valid_frame(64, &nine_byte_schema, &nine_byte_vals)?;

    let cap_probes = [
        // CAP=0 with empty schema -> ok, out_cap=8 -> ok:8; out_cap=7 -> err:11.
        CodecParams {
            max_size: 64,
            cap_sel: 0,
            fmt_id: XCDR2_FORMAT_ID_MIN,
            out_cap: 12,
            schema: vec![],
            vals: vec![],
            rx_frame: vec![0, 9, 0, 0, 0, 0, 0, 0],
        },
        CodecParams {
            max_size: 64,
            cap_sel: 0,
            fmt_id: XCDR2_FORMAT_ID_MAX,
            out_cap: 7,
            schema: vec![],
            vals: vec![],
            rx_frame: vec![0, 9, 0, 0, 0, 0, 0, 0],
        },
        // CAP=0 with 8-byte schema -> OUT_OF_RANGE (11).
        CodecParams {
            max_size: 64,
            cap_sel: 0,
            fmt_id: XCDR2_FORMAT_ID_MIN,
            out_cap: 32,
            schema: status_schema.clone(),
            vals: status_vals.clone(),
            rx_frame: valid_status_frame.clone(),
        },
        // CAP=0 with 8-byte schema AND bad fmt_id -> INVALID_ARGUMENT (3) wins!
        CodecParams {
            max_size: 64,
            cap_sel: 0,
            fmt_id: 0xefff,
            out_cap: 32,
            schema: status_schema.clone(),
            vals: status_vals.clone(),
            rx_frame: valid_status_frame.clone(),
        },
        // CAP=8 with 9-byte schema -> OUT_OF_RANGE (11).
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: XCDR2_FORMAT_ID_MIN,
            out_cap: 32,
            schema: nine_byte_schema.clone(),
            vals: nine_byte_vals.clone(),
            rx_frame: valid_nine_frame.clone(),
        },
        // CAP=32 with 9-byte schema -> ok!
        CodecParams {
            max_size: 64,
            cap_sel: 32,
            fmt_id: 0xf123,
            out_cap: 32,
            schema: nine_byte_schema,
            vals: nine_byte_vals,
            rx_frame: valid_nine_frame,
        },
    ];
    for p in &cap_probes {
        let id = format!("codec_{:03}", cases.len());
        cases.push(eval_codec_case(id, p)?);
    }

    // 3. Pack errors, encode_framed short buffer, and decode_framed corruptions.
    let mut bad_gap_frame = valid_status_frame.clone();
    if let Some(slot) = bad_gap_frame.get_mut(9) {
        *slot = 0xff;
    }
    let mut bad_bool_frame = valid_status_frame.clone();
    if let Some(slot) = bad_bool_frame.get_mut(8) {
        *slot = 2;
    }
    let mut bad_opt_frame = valid_status_frame.clone();
    if let Some(slot) = bad_opt_frame.get_mut(3) {
        *slot = 4;
    }
    let mut bad_writer_frame = valid_status_frame.clone();
    if let Some(slot) = bad_writer_frame.get_mut(4) {
        *slot = 4;
    }

    let op_probes = [
        // ValueCount error on pack + truncated rx_frame.
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: 0xf010,
            out_cap: 32,
            schema: status_schema.clone(),
            vals: vec![vec![1]],
            rx_frame: valid_status_frame.get(..7).unwrap_or(&[]).to_vec(),
        },
        // InvalidValue{0} on pack + non-canonical option rx_frame.
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: 0xf011,
            out_cap: 32,
            schema: status_schema.clone(),
            vals: vec![vec![2], vec![0, 0], vec![0, 0, 0, 0]],
            rx_frame: bad_opt_frame,
        },
        // InvalidValue{2} on pack + nonzero internal gap rx_frame.
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: 0xf012,
            out_cap: 32,
            schema: status_schema.clone(),
            vals: vec![vec![1], vec![0, 0], vec![0, 0, 0]],
            rx_frame: bad_gap_frame,
        },
        // encode_framed OUT_OF_RANGE (out_cap = 15 < 16) + invalid Boolean rx_frame.
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: 0xf013,
            out_cap: 15,
            schema: status_schema.clone(),
            vals: status_vals.clone(),
            rx_frame: bad_bool_frame,
        },
        // Exact out_cap = 16 + unknown writer rx_frame.
        CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: 0xf014,
            out_cap: 16,
            schema: status_schema,
            vals: status_vals,
            rx_frame: bad_writer_frame,
        },
    ];
    for p in &op_probes {
        let id = format!("codec_{:03}", cases.len());
        cases.push(eval_codec_case(id, p)?);
    }

    // 4. Randomized codec vectors.
    while cases.len() < CODEC_VECTORS {
        let schema = rng.pick_valid_schema(5, true);
        let fields: Vec<Xcdr2Field<'_>> = schema.iter().map(FieldSpec::as_field).collect();
        let sc = SizeClass::new(CodecBounds { max_size: 256 }, &fields)
            .map_err(|e| format!("codec random schema setup failed: {e:?}"))?;
        let extent = usize::try_from(sc.extent()).unwrap_or(256);

        let mut vals = Vec::with_capacity(schema.len());
        for spec in &schema {
            vals.push(rng.pick_valid_value(spec)?);
        }
        let mut rx_frame = encode_valid_frame(256, &schema, &vals)?;

        let cap_sel = match rng.range_u64(5) {
            0 => 0,
            1..=2 => 8,
            _ => 32,
        };
        let fmt_id = match rng.range_u64(6) {
            0 => 0xefff,
            1 => 0xffff,
            2 => u16::try_from(rng.range_u64(0xf000)).unwrap_or(0),
            _ => XCDR2_FORMAT_ID_MIN.saturating_add(
                u16::try_from(
                    rng.range_u64(u64::from(XCDR2_FORMAT_ID_MAX - XCDR2_FORMAT_ID_MIN + 1)),
                )
                .unwrap_or(0),
            ),
        };

        // Optionally fault pack values.
        match rng.range_u64(6) {
            0 => {
                vals.push(vec![0]);
            }
            1 if !vals.is_empty() => {
                let idx = rng.range_usize(vals.len());
                if let (Some(spec), Some(slot)) = (schema.get(idx), vals.get_mut(idx)) {
                    if spec.kind == Xcdr2Primitive::Boolean {
                        if let Some(b) = slot.first_mut() {
                            *b = 2;
                        }
                    } else {
                        slot.push(0);
                    }
                }
            }
            _ => {}
        }

        // Optionally fault rx_frame.
        match rng.range_u64(5) {
            0 => {
                let cut = rng.range_usize(rx_frame.len());
                rx_frame.truncate(cut);
            }
            1 => {
                if let Some(slot) = rx_frame.get_mut(2) {
                    *slot = 1;
                }
            }
            2 if rx_frame.len() > 8 => {
                let off = 8 + rng.range_usize(rx_frame.len() - 8);
                if let Some(slot) = rx_frame.get_mut(off) {
                    *slot = slot.wrapping_add(2);
                }
            }
            _ => {}
        }

        let out_cap = match rng.range_u64(4) {
            0 => extent.saturating_sub(1),
            1 => extent,
            _ => extent.saturating_add(rng.range_usize(8)),
        };

        let id = format!("codec_{:03}", cases.len());
        cases.push(eval_codec_case(
            id,
            &CodecParams {
                max_size: 256,
                cap_sel,
                fmt_id,
                out_cap,
                schema,
                vals,
                rx_frame,
            },
        )?);
    }

    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Corpus generation, Lean invocation, comparator, and negative controls      */
/* -------------------------------------------------------------------------- */

/// Generate the full deterministic 660-vector DRT corpus and compute Rust verdicts.
///
/// # Errors
///
/// Returns an error if any internal invariant fails during corpus construction.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(TOTAL_VECTORS);
    cases.extend(build_prim_cases(&mut rng));
    cases.extend(build_scalar_cases(&mut rng)?);
    cases.extend(build_schema_cases(&mut rng)?);
    cases.extend(build_rt_cases(&mut rng)?);
    cases.extend(build_decode_cases(&mut rng)?);
    cases.extend(build_codec_cases(&mut rng)?);
    if cases.len() != TOTAL_VECTORS {
        return Err(format!(
            "internal DRT corpus size mismatch: expected {TOTAL_VECTORS}, got {}",
            cases.len()
        ));
    }
    Ok(cases)
}

/// Invoke the compiled Lean 4 `up-wire-xcdrv2-drt` oracle on a batch of input lines.
///
/// # Errors
///
/// Returns an error if the binary cannot be spawned, returns a non-zero exit status, or emits
/// a different number of verdict lines than input lines.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "failed to open Lean oracle stdin".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with status {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle emitted non-UTF-8 stdout: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single Rust verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let baseline: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let mut mutated = baseline;
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 6 deliberately perturbed adversarial inputs (one per
/// category) to the LIVE Lean oracle vs unperturbed Rust evaluations and verify all 6 diverge,
/// proving the live Lean oracle actively computes spec verdicts rather than rubber-stamping.
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 6 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    // 1. prim: Boolean admits bits=1 in Rust vs perturbed bits=2 (admits=0) in Lean.
    let c_prim = eval_prim_case(
        "neg_prim".to_owned(),
        &PrimParams {
            kind: Xcdr2Primitive::Boolean,
            pos: 0,
            pad_len: 1,
            bits: 1,
            enc_body_len: 1,
            dims: vec![],
            val_bytes: vec![1],
        },
    );
    let bad_prim = "prim neg_prim 10 0 1 2 1 0 01";

    // 2. scalar: I16::encode_signed(-32768) succeeds in Rust vs perturbed -32769 (OutOfRange) in Lean.
    let c_scalar = eval_scalar_case(
        "neg_scalar".to_owned(),
        &ScalarParams {
            kind: Xcdr2Primitive::I16,
            raw_bits: 0x8000,
            signed_val: -32_768,
            unsigned_val: 0,
            dec_bytes: vec![0x00, 0x80],
        },
    )?;
    let bad_scalar = "scalar neg_scalar 2 32768 -32769 0 0080";

    // 3. schema: U16[3] with max_size=16 succeeds in Rust vs perturbed max_size=15 (ExceedsBound) in Lean.
    let s3 = vec![FieldSpec::array(b"g", Xcdr2Primitive::U16, &[3])];
    let c_schema = eval_schema_case("neg_schema".to_owned(), 16, &s3)?;
    let bad_schema = "schema neg_schema 15 1 67 3 0 1 3 0";

    // 4. rt: [Boolean, U16] valid values in Rust vs perturbed Boolean=2 (InvalidValue{0}) in Lean.
    let s4 = vec![
        FieldSpec::scalar(b"a", Xcdr2Primitive::Boolean),
        FieldSpec::scalar(b"b", Xcdr2Primitive::U16),
    ];
    let c_rt = eval_rt_case(
        "neg_rt".to_owned(),
        64,
        16,
        &s4,
        &[vec![1], vec![0x34, 0x12]],
    )?;
    let bad_rt = "rt neg_rt 64 16 2 61 10 0 0 0 62 3 0 0 0 2 02 3412";

    // 5. decode: canonical frame succeeds in Rust vs perturbed non-canonical option byte 3 (0x04) in Lean.
    let c_decode = eval_decode_case(
        "neg_decode".to_owned(),
        64,
        &s4,
        &[0, 9, 0, 0, 4, 0, 0, 0, 1, 0, 0x34, 0x12],
    )?;
    let bad_decode = "decode neg_decode 64 2 61 10 0 0 0 62 3 0 0 0 000900040400000001003412";

    // 6. codec: private-use format ID 0xF000 succeeds in Rust vs perturbed 0xEFFF (INVALID_ARGUMENT) in Lean.
    let c_codec = eval_codec_case(
        "neg_codec".to_owned(),
        &CodecParams {
            max_size: 64,
            cap_sel: 8,
            fmt_id: XCDR2_FORMAT_ID_MIN,
            out_cap: 16,
            schema: s4,
            vals: vec![vec![1], vec![0x34, 0x12]],
            rx_frame: vec![0, 9, 0, 0, 4, 0, 0, 0, 1, 0, 0x34, 0x12],
        },
    )?;
    let bad_codec =
        "codec neg_codec 64 8 61439 16 2 61 10 0 0 0 62 3 0 0 0 2 01 3412 000900000400000001003412";

    let rust_cases = [c_prim, c_scalar, c_schema, c_rt, c_decode, c_codec];
    let perturbed = [
        bad_prim, bad_scalar, bad_schema, bad_rt, bad_decode, bad_codec,
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Resolve the default path to the compiled Lean oracle binary (`proofs/.lake/build/bin/up-wire-xcdrv2-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_WIRE_XCDRV2_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../proofs/.lake/build/bin/up-wire-xcdrv2-drt")
}

/// Run the full 660-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}

#[cfg(test)]
mod tests {
    use super::{FieldSpec, Rng, TOTAL_VECTORS, Xcdr2Primitive, generate_corpus};

    #[test]
    fn pick_valid_value_rejects_huge_field_without_allocating() -> Result<(), String> {
        let mut rng = Rng::new(0xDEAD_BEEF_0123_4567);
        let huge = FieldSpec::array(b"huge", Xcdr2Primitive::U8, &[0x8000_0000]);
        if rng.pick_valid_value(&huge).is_ok() {
            return Err("expected pick_valid_value to reject 2 GiB field".to_owned());
        }
        let corpus = generate_corpus(0xDEAD_BEEF_0123_4567)?;
        if corpus.len() != TOTAL_VECTORS {
            return Err(format!(
                "expected {TOTAL_VECTORS} vectors for alternate seed, got {}",
                corpus.len()
            ));
        }
        Ok(())
    }
}
