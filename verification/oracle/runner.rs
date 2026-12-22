// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-xcdrv2 C2. Reads harness vectors (`<case-id>\t<op>\t<arg>...`) on
//! stdin and prints one observation per case, field for field in the format of
//! `oracle/lean/Oracle.lean`. Both runners build the same declaration, value and frame from the
//! integer recipe below; this runner then asks the production crate, through its public API
//! only, for every result.
//!
//! Recipe (shared with the Lean oracle):
//! * kinds 0..=10: i8 u8 i16 u16 i32 u32 i64 u64 f32 f64 boolean;
//! * dimensions 0..=5: `[]`, `[3]`, `[2, 2]`, `[0]`, `[65536, 65536]`, `[65536, 32768]`;
//! * names 0..=3: `"a"`, `"b"`, `"c"`, `""`;
//! * defaults 0..=3: none, `size` octets of 01, `size + 1` zero octets, `size` octets of 02
//!   (a member larger than 64 octets gets one or two octets instead);
//! * limits 0..=4: 64, 12, 8, 1024, 2^32 + 8;
//! * a declaration is `nf` (0..=3) members `(kind, dims, default, name)`, then a limit.
use std::io::{self, BufRead, Write};
use up_wire_xcdrv2::{
    padding, CodecBounds, DecodedBody, EncodedScalar, ScalarError, SetupError, SizeClass,
    Xcdr2Encoded, Xcdr2Error, Xcdr2Field, Xcdr2Primitive, Xcdr2Wire,
};

const KINDS: [Xcdr2Primitive; 11] = [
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
const DIMS: [&[u32]; 6] = [&[], &[3], &[2, 2], &[0], &[65536, 65536], &[65536, 32768]];
const NAMES: [&[u8]; 4] = [b"a", b"b", b"c", b""];
const LIMITS: [u64; 5] = [64, 12, 8, 1024, 4_294_967_304];
/// Bodies above this many octets are not materialised by either runner.
const LARGE: u64 = 4096;

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0))
        .collect()
}

fn flag(b: bool) -> &'static str {
    if b {
        "1"
    } else {
        "0"
    }
}

fn kind(i: u64) -> Xcdr2Primitive {
    KINDS[(i as usize).min(10)]
}

fn width(i: u64) -> u64 {
    kind(i).width()
}

/// Declared size of a recipe member, as the spec's `size` (unbounded).
fn spec_size(k: u64, d: u64) -> u128 {
    DIMS[d as usize]
        .iter()
        .fold(u128::from(width(k)), |a, x| a * u128::from(*x))
}

fn default_bits(k: u64, d: u64, sel: u64) -> Option<Vec<u8>> {
    let size = spec_size(k, d);
    let small = size <= 64;
    match sel {
        0 => None,
        1 => Some(vec![1; if small { size as usize } else { 1 }]),
        2 => Some(vec![0; if small { size as usize + 1 } else { 2 }]),
        _ => Some(vec![2; if small { size as usize } else { 1 }]),
    }
}

fn setup_name(e: SetupError) -> &'static str {
    match e {
        SetupError::TooManyFields => "TooManyFields",
        SetupError::EmptyDimension => "EmptyDimension",
        SetupError::InvalidDefault => "InvalidDefault",
        SetupError::BodyTooLarge => "BodyTooLarge",
        SetupError::ExceedsBound => "ExceedsBound",
        SetupError::DuplicateName => "DuplicateName",
    }
}

fn codec_name(e: Xcdr2Error) -> &'static str {
    match e {
        Xcdr2Error::ValueCount => "ValueCount",
        Xcdr2Error::InvalidValue { .. } => "InvalidValue",
        Xcdr2Error::OutputTooSmall => "OutputTooSmall",
        Xcdr2Error::Truncated => "Truncated",
        Xcdr2Error::Encapsulation => "Encapsulation",
        Xcdr2Error::LengthMismatch => "LengthMismatch",
        Xcdr2Error::Misaligned => "Misaligned",
        Xcdr2Error::UnknownWriter => "UnknownWriter",
        Xcdr2Error::InvalidBoolean => "InvalidBoolean",
    }
}

fn scalar_name(e: ScalarError) -> String {
    match e {
        ScalarError::KindMismatch => "KindMismatch",
        ScalarError::OutOfRange => "OutOfRange",
        ScalarError::LengthMismatch => "LengthMismatch",
    }
    .to_string()
}

fn element(r: Result<EncodedScalar, ScalarError>) -> String {
    r.map_or_else(scalar_name, |e| hex(e.as_bytes()))
}

fn number<T: ToString>(r: Result<T, ScalarError>) -> String {
    r.map_or_else(scalar_name, |v| v.to_string())
}

/// Members of a decoded body, read by index and in one pass. The two must agree.
fn members(body: &DecodedBody<'_, '_>, count: usize) -> String {
    let indexed: Vec<_> = (0..=count).map(|i| body.member(i)).collect();
    let passed: Vec<_> = body.members().map(Some).chain([None]).collect();
    if indexed != passed {
        return "disagree".to_string();
    }
    indexed
        .into_iter()
        .map(|m| m.map_or_else(|| "none".to_string(), hex))
        .collect::<Vec<_>>()
        .join(",")
}

/// The declaration recipe in `a[0..14]`: member count, three members, limit.
struct Recipe {
    members: Vec<(u64, u64, u64, u64)>,
    defaults: Vec<Option<Vec<u8>>>,
    limit: u64,
}

impl Recipe {
    fn new(a: &[u64]) -> Self {
        let nf = a[0] as usize;
        let members: Vec<_> = (0..nf)
            .map(|j| (a[1 + 4 * j], a[2 + 4 * j], a[3 + 4 * j], a[4 + 4 * j]))
            .collect();
        let defaults = members
            .iter()
            .map(|&(k, d, s, _)| default_bits(k, d, s))
            .collect();
        Recipe {
            members,
            defaults,
            limit: LIMITS[a[13] as usize],
        }
    }

    fn fields(&self) -> Vec<Xcdr2Field<'_>> {
        self.members
            .iter()
            .zip(&self.defaults)
            .map(|(&(k, d, _, n), def)| Xcdr2Field {
                default_bits: def.as_deref(),
                ..Xcdr2Field::array(NAMES[n as usize], kind(k), DIMS[d as usize])
            })
            .collect()
    }
}

/// Value octets of member `j`: legal content, a wrong length, or an illegal Boolean octet.
fn member_value(k: u64, d: u64, j: u64, sel: u64, seed: u64) -> Vec<u8> {
    let size = spec_size(k, d) as u64;
    let boolean = k == 10;
    let len = if sel == 2 { size + 1 } else { size };
    (0..len)
        .map(|i| {
            if sel == 3 && boolean && i == 0 {
                2
            } else if boolean {
                ((seed + j + i) % 2) as u8
            } else {
                ((seed + 31 * j + 7 * i) % 256) as u8
            }
        })
        .collect()
}

fn op_prim(a: &[u64], oct: &[u8]) -> String {
    let k = kind(a[0]);
    let (pos, bits) = (a[1], a[2]);
    let legal = k.admits(bits);
    format!(
        "width={}\tgap={}\tadmits={}\tenc={}\tdec={}\tsenc={}\tsdec={}\tuenc={}\tudec={}\t\
         pad={}\tbranch={}",
        k.width(),
        k.gap(pos),
        flag(legal),
        element(k.encode_scalar(bits)),
        number(k.decode_scalar(oct)),
        element(k.encode_signed(bits as i64)),
        number(k.decode_signed(oct)),
        element(k.encode_unsigned(bits)),
        number(k.decode_unsigned(oct)),
        padding(pos),
        if legal { "legal" } else { "illegal" }
    )
}

fn op_field(a: &[u64]) -> String {
    let def = default_bits(a[0], a[1], a[2]).unwrap_or_default();
    let field = Xcdr2Field::array(b"f", kind(a[0]), DIMS[a[1] as usize]);
    let (size, branch) = match field.size() {
        Some(s) => (s.to_string(), "sized"),
        None => ("none".to_string(), "unsized"),
    };
    format!(
        "size={size}\tadmits={}\tbranch={branch}",
        flag(field.admits(&def))
    )
}

fn op_encoded(n: u64) -> String {
    match Xcdr2Encoded::new(n) {
        Some(e) => format!(
            "header={}\tbody={}\tpad={}\tlength={}\tbranch=valid",
            hex(&e.header()),
            e.body_length(),
            e.padding(),
            e.length()
        ),
        None => "header=none\tbranch=refused".to_string(),
    }
}

fn op_setup(a: &[u64]) -> String {
    let r = Recipe::new(a);
    let fields = r.fields();
    let bounds = CodecBounds { max_size: r.limit };
    let class: Result<SizeClass, SetupError> = SizeClass::new(bounds, &fields);
    match class {
        Ok(c) => format!(
            "body={}\textent={}\tbranch=accepted",
            c.body_length(),
            c.extent()
        ),
        Err(e) => format!("refusal={}\tbranch={}", setup_name(e), setup_name(e)),
    }
}

/// `encode` observes the output buffer. `roundtrip` also decodes each successful frame.
fn op_encode(a: &[u64], decode_back: bool) -> String {
    let r = Recipe::new(a);
    let fields = r.fields();
    let wire = match Xcdr2Wire::new(CodecBounds { max_size: r.limit }, &fields) {
        Ok(w) => w,
        Err(e) => return format!("refusal={}\tbranch=setup", setup_name(e)),
    };
    let extent = wire.size_class().extent();
    if wire.size_class().body_length() > LARGE {
        return format!("extent={extent}\tbranch=setup");
    }
    let seed = a[18];
    let mut values: Vec<Vec<u8>> = r
        .members
        .iter()
        .enumerate()
        .map(|(j, &(k, d, _, _))| member_value(k, d, j as u64, a[14 + j], seed))
        .collect();
    match a[17] {
        2 => {
            values.pop();
        }
        3 => values.push(vec![0]),
        _ => {}
    }
    let views: Vec<&[u8]> = values.iter().map(Vec::as_slice).collect();
    let out_len = match a[19] {
        0 => extent,
        1 => extent - 1,
        _ => extent + 3,
    };
    let mut out = vec![0xaa; out_len as usize];
    let used = match wire.encoder().encode_into(&views, &mut out) {
        Ok(used) => used,
        Err(e) => {
            let member = match e {
                Xcdr2Error::InvalidValue { index } => format!("\tmember={index}"),
                _ => String::new(),
            };
            return format!("out={}{member}\tbranch={}", hex(&out), codec_name(e));
        }
    };
    let back = if !decode_back {
        String::new()
    } else {
        match wire.decoder().decode(&out[..used]) {
            Ok(body) => format!("\tmembers={}", members(&body, fields.len())),
            Err(e) => format!("\tmembers={}", codec_name(e)),
        }
    };
    format!("out={}\tlength={used}{back}\tbranch=ok", hex(&out))
}

fn op_decode(a: &[u64], arg: &[u8]) -> String {
    let r = Recipe::new(a);
    let fields = r.fields();
    let wire = match Xcdr2Wire::new(CodecBounds { max_size: r.limit }, &fields) {
        Ok(w) => w,
        Err(e) => return format!("refusal={}\tbranch=setup", setup_name(e)),
    };
    let declared = wire.size_class().body_length();
    if declared > LARGE {
        return format!("body={declared}\tbranch=setup");
    }
    let body_len = match a[14] {
        0 | 1 => declared,
        2 => declared + 1,
        _ => arg.len() as u64,
    };
    let body: Vec<u8> = (0..body_len as usize)
        .map(|i| if arg.is_empty() { 0 } else { arg[i % arg.len()] })
        .collect();
    let pad = padding(body_len);
    let encap: [u8; 2] = match a[15] {
        0 | 1 => [0, 9],
        2 => [0, 1],
        _ => [1, 9],
    };
    let options = match a[16] {
        0..=2 => pad as u8,
        3 => (pad + 4) as u8,
        4 => ((pad + 1) % 4) as u8,
        _ => 0xff,
    };
    let dheader: u64 = match a[17] {
        0 | 1 => body_len,
        2 => body_len + 1,
        3 => declared,
        _ => 0xffff_ffff,
    };
    let mut frame = vec![encap[0], encap[1], 0, options];
    frame.extend_from_slice(&(dheader as u32).to_le_bytes());
    frame.extend_from_slice(&body);
    let tail = match a[18] {
        0..=2 => pad,
        _ => pad + 1,
    };
    frame.extend(std::iter::repeat_n(0u8, tail as usize));
    if a[18] == 4 {
        frame.truncate(frame.len() / 2);
    }
    let decoder = wire.decoder();
    match decoder.decode(&frame) {
        Ok(b) => format!(
            "body={}\tmembers={}\tbranch=ok",
            hex(b.as_bytes()),
            members(&b, fields.len())
        ),
        Err(e) => format!("refusal={}\tbranch={}", codec_name(e), codec_name(e)),
    }
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() < 2 {
            continue;
        }
        let (case, op) = (parts[0], parts[1]);
        let args = &parts[2..];
        let ints = |n: usize| -> Vec<u64> { args[..n].iter().map(|s| s.parse().unwrap_or(0)).collect() };
        let row = match op {
            "prim" => op_prim(&ints(3), &unhex(args[3])),
            "field" => op_field(&ints(3)),
            "encoded" => op_encoded(ints(1)[0]),
            "setup" => op_setup(&ints(14)),
            "encode" | "roundtrip" => op_encode(&ints(20), op == "roundtrip"),
            "decode" | "frame" => op_decode(&ints(19), &unhex(args[19])),
            _ => "branch=unknown".to_string(),
        };
        let _ = writeln!(out, "{case}\t{op}\t{row}");
    }
}
