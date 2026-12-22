-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Xcdr

/-!
# G10 oracle: the pinned XCDR2 specification on the harness corpus

Imports only the pinned `UPProtocol.Spec.Wires.Xcdr` module (and its pinned closure). No
extracted model, proof module or Aeneas library is linked. Each stdin line is one harness vector
`<case-id>\t<op>\t<arg>...`; each stdout line is the specification's observation
`<case-id>\t<op>\t<field>=<value>...\tbranch=<label>`, in the format of
`verification/oracle/runner.rs`. The declaration, value and frame recipe is shared with the Rust
runner (see its header). Scalar legality is the spec's `Scalar` invariant and member names are
octet strings mapped to the characters with the same code points.

A refusal is reported with its reason: the first failing conjunct of `validSchema` (setup) or
the first failing rung of `structural` followed by `scan` (decode), named after the Rust
variant. Each reason is computed from spec definitions and must agree with `validSchema` and
`decode` themselves; a disagreement prints `unexpected`.
-/

open UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace XcdrOracle

def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex (bs : Bytes) : String :=
  if bs.isEmpty then "-" else
    String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

def nybble (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def unhex (s : String) : Bytes :=
  let rec parse : List Char → Bytes
    | a :: b :: tail => BitVec.ofNat 8 (16 * nybble a + nybble b) :: parse tail
    | _ => []
  if s == "-" then [] else parse s.toList

def flag (b : Bool) : String := if b then "1" else "0"

def kinds : List Primitive := [.i8, .u8, .i16, .u16, .i32, .u32, .i64, .u64, .f32, .f64, .boolean]
def kind (i : Nat) : Primitive := kinds.getD (min i 10) .boolean
def dimsT : List (List Nat) := [[], [3], [2, 2], [0], [65536, 65536], [65536, 32768]]
def dims (i : Nat) : List Nat := dimsT.getD i []
def names : List String := ["a", "b", "c", ""]
def limits : List Nat := [64, 12, 8, 1024, 4294967304]
def large : Nat := 4096

/-- The spec's unbounded `size` of a recipe member. -/
def specSize (k d : Nat) : Nat := size ⟨"", kind k, dims d, false, none⟩

def defaultBits (k d sel : Nat) : Option Bytes :=
  let n := specSize k d
  let small := decide (n ≤ 64)
  match sel with
  | 0 => none
  | 1 => some (List.replicate (if small then n else 1) 1)
  | 2 => some (List.replicate (if small then n + 1 else 2) 0)
  | _ => some (List.replicate (if small then n else 1) 2)

/-- Spec `Scalar` legality: the bits fit the width, and a Boolean word is 0 or 1. -/
def legal (k : Primitive) (n : Nat) : Bool := decide (n < 2 ^ (8 * width k)) && (k != .boolean || decide (n ≤ 1))

/-- Members the Rust core represents: positive dimensions and a size below 2^32. -/
def sized (f : Field) : Bool := f.dimensions.all (0 < ·) && decide (size f < 2 ^ 32)

def defaultOK (f : Field) : Bool :=
  match f.defaultBits with
  | none => true
  | some bs => sized f && validBits f bs

def memberReason : Schema → Option String
  | [] => none
  | f :: fs =>
    if !f.dimensions.all (fun d => decide (0 < d)) then some "EmptyDimension"
    else if !defaultOK f then some "InvalidDefault"
    else memberReason fs

/-- First failing conjunct of `validSchema`, in the order the setup checks run. -/
def setupReason (limit : Nat) (s : Schema) : Option String :=
  if 268402688 < s.length then some "TooManyFields"
  else match memberReason s with
    | some r => some r
    | none =>
      if 2 ^ 32 ≤ bodyLength 8 s then some "BodyTooLarge"
      else if limit < extent s then some "ExceedsBound"
      else if (s.map Field.name).Nodup then none
      else some "DuplicateName"

/-- `some reason` for a declaration `validSchema` refuses, cross-checked against `setupReason`. -/
def setup (limit : Nat) (s : Schema) : Option String :=
  match validSchema limit s, setupReason limit s with
  | true, none => none
  | false, some r => some r
  | _, _ => some "unexpected"

/-- First failing rung of `structural` for the single writer `s`, then the Boolean `scan`. -/
def decodeReason (s : Schema) (bs : Bytes) : Option String :=
  if bs.length < 8 then some "Truncated"
  else if bs.take 2 ≠ [0, 9] then some "Encapsulation"
  else if bs.length ≠ 8 + delimiter bs + trailer bs then some "LengthMismatch"
  else if bs.length % 4 ≠ 0 then some "Misaligned"
  else if bodyLength 8 s ≠ delimiter bs then some "UnknownWriter"
  else if !scan 8 s (bodyBytes bs) then some "InvalidBoolean"
  else none

/-- The declaration recipe in `a[0..14]`. -/
def schemaOf (a : Array Nat) : Schema × Nat :=
  let nf := a[0]!
  let fs := (List.range nf).map fun j =>
    let k := a[1 + 4 * j]!
    let d := a[2 + 4 * j]!
    ({ name := names.getD a[4 + 4 * j]! "", kind := kind k, dimensions := dims d, mandatory := false,
       defaultBits := defaultBits k d a[3 + 4 * j]! } : Field)
  (fs, limits.getD a[13]! 0)

def memberValue (k d j sel seed : Nat) : Bytes :=
  let n := specSize k d
  let len := if sel == 2 then n + 1 else n
  (List.range len).map fun i =>
    if sel == 3 && k == 10 && i == 0 then 2
    else if k == 10 then BitVec.ofNat 8 ((seed + j + i) % 2)
    else BitVec.ofNat 8 ((seed + 31 * j + 7 * i) % 256)

def isSigned (k : Primitive) : Bool := k == .i8 || k == .i16 || k == .i32 || k == .i64
def isUnsigned (k : Primitive) : Bool := k == .u8 || k == .u16 || k == .u32 || k == .u64

/-- The spec `Scalar` of a signed kind with the low bits of `n`. -/
def scalarOf (k : Primitive) (h : k ≠ .boolean) (n : Nat) : Scalar k :=
  ⟨BitVec.ofNat _ n, fun hb => absurd hb h⟩

/-- `bits` read as a 64-bit signed integer `v`: the pattern of the `Scalar` with `signed = v`. -/
def signedEnc (k : Primitive) (bits : Nat) : String :=
  if h : k = .boolean then "KindMismatch"
  else if !isSigned k then "KindMismatch"
  else
    let x := scalarOf k h bits
    if signed x == (BitVec.ofNat 64 bits).toInt then hex (writeLE (width k) x.bits.toNat)
    else "OutOfRange"

def signedDec (k : Primitive) (oct : Bytes) : String :=
  if h : k = .boolean then "KindMismatch"
  else if !isSigned k then "KindMismatch"
  else if oct.length != width k then "LengthMismatch"
  else toString (signed (scalarOf k h (readLE oct)))

def opPrim (a : Array Nat) (oct : Bytes) : String :=
  let k := kind a[0]!
  let pos := a[1]!
  let bits := a[2]!
  let enc := if legal k bits then hex (writeLE (width k) bits) else "OutOfRange"
  let dec := if oct.length != width k then "LengthMismatch"
    else if legal k (readLE oct) then toString (readLE oct) else "OutOfRange"
  s!"width={width k}\tgap={gap pos ⟨"", k, [], false, none⟩}\tadmits={flag (legal k bits)}\tenc={enc}\tdec={dec}\tsenc={signedEnc k bits}\tsdec={signedDec k oct}\tuenc={if isUnsigned k then enc else "KindMismatch"}\tudec={if isUnsigned k then dec else "KindMismatch"}\tpad={padding pos}\tbranch={if legal k bits then "legal" else "illegal"}"

def opField (a : Array Nat) : String :=
  let f : Field := ⟨"f", kind a[0]!, dims a[1]!, false, none⟩
  let bits := (defaultBits a[0]! a[1]! a[2]!).getD []
  let sz := if sized f then toString (size f) else "none"
  s!"size={sz}\tadmits={flag (sized f && validBits f bits)}\tbranch={if sized f then "sized" else "unsized"}"

def opEncoded (n : Nat) : String :=
  if n < 2 ^ 32 then
    let body : Bytes := List.replicate n 0
    s!"header={hex ((frame body).take 8)}\tbody={n}\tpad={padding n}\tlength={(frame body).length}\tbranch=valid"
  else "header=none\tbranch=refused"

def opSetup (a : Array Nat) : String :=
  let (s, limit) := schemaOf a
  match setup limit s with
  | some r => s!"refusal={r}\tbranch={r}"
  | none => s!"body={bodyLength 8 s}\textent={extent s}\tbranch=accepted"

/-- Index of the first member whose bits fail `validBits`. -/
def firstInvalid (k : Nat) : Schema → Value → Option Nat
  | f :: fs, b :: bs => if validBits f b then firstInvalid (k + 1) fs bs else some k
  | _, _ => none

/-- `encode` observes the output buffer. `roundtrip` also decodes each successful frame. -/
def opEncode (a : Array Nat) (decodeBack : Bool) : String :=
  let (s, limit) := schemaOf a
  match setup limit s with
  | some r => s!"refusal={r}\tbranch=setup"
  | none =>
    if large < bodyLength 8 s then s!"extent={extent s}\tbranch=setup" else
    let seed := a[18]!
    let base := (List.range s.length).map fun j =>
      memberValue a[1 + 4 * j]! a[2 + 4 * j]! j a[14 + j]! seed
    let v : Value := match a[17]! with
      | 2 => base.dropLast
      | 3 => base ++ [[0]]
      | _ => base
    let ext := extent s
    let outLen := match a[19]! with
      | 0 => ext
      | 1 => ext - 1
      | _ => ext + 3
    let out : Bytes := List.replicate outLen 0xaa
    match encode limit s v with
    | none =>
      if s.length != v.length then s!"out={hex out}\tbranch=ValueCount"
      else match firstInvalid 0 s v with
        | some k => s!"out={hex out}\tmember={k}\tbranch=InvalidValue"
        | none => "unexpected"
    | some bytes =>
      if out.length < bytes.length then s!"out={hex out}\tbranch=OutputTooSmall"
      else
        let back := if !decodeBack then "" else match decode ⟨s, [], limit⟩ bytes with
          | some w => s!"\tmembers={String.intercalate "," (w.map hex ++ ["none"])}"
          | none => "\tmembers=refused"
        s!"out={hex (bytes ++ out.drop bytes.length)}\tlength={bytes.length}{back}\tbranch=ok"

def opDecode (a : Array Nat) (arg : Bytes) : String :=
  let (s, limit) := schemaOf a
  let e : Endpoint := ⟨s, [], limit⟩
  match setup limit s with
  | some r => if ready e then "unexpected" else s!"refusal={r}\tbranch=setup"
  | none =>
    if !ready e then "unexpected" else
    let declared := bodyLength 8 s
    if large < declared then s!"body={declared}\tbranch=setup" else
    let bodyLen := match a[14]! with
      | 0 | 1 => declared
      | 2 => declared + 1
      | _ => arg.length
    let body : Bytes := (List.range bodyLen).map fun i => if arg.isEmpty then 0 else arg.getD (i % arg.length) 0
    let pad := padding bodyLen
    let encap : Bytes := match a[15]! with
      | 0 | 1 => [0, 9]
      | 2 => [0, 1]
      | _ => [1, 9]
    let options : Octet := match a[16]! with
      | 0 | 1 | 2 => BitVec.ofNat 8 pad
      | 3 => BitVec.ofNat 8 (pad + 4)
      | 4 => BitVec.ofNat 8 ((pad + 1) % 4)
      | _ => 0xff
    let dheader := match a[17]! with
      | 0 | 1 => bodyLen
      | 2 => bodyLen + 1
      | 3 => declared
      | _ => 0xffffffff
    let tail := match a[18]! with
      | 0 | 1 | 2 => pad
      | _ => pad + 1
    let full := encap ++ [0, options] ++ writeLE 4 dheader ++ body ++ List.replicate tail 0
    let bs := if a[18]! == 4 then full.take (full.length / 2) else full
    match decode e bs, decodeReason s bs with
    | none, some r => s!"refusal={r}\tbranch={r}"
    | some v, none =>
      let members := (v.map hex) ++ ["none"]
      s!"body={hex (bodyBytes bs)}\tmembers={String.intercalate "," members}\tbranch=ok"
    | _, _ => "unexpected"

def nats (args : List String) (n : Nat) : Array Nat := ((args.take n).map String.toNat!).toArray

def run (line : String) : Option String :=
  match line.splitOn "\t" with
  | case :: op :: args =>
    let row := match op with
      | "prim" => opPrim (nats args 3) (unhex (args.getD 3 "-"))
      | "field" => opField (nats args 3)
      | "encoded" => opEncoded (nats args 1)[0]!
      | "setup" => opSetup (nats args 14)
      | "encode" | "roundtrip" => opEncode (nats args 20) (op == "roundtrip")
      | "decode" | "frame" => opDecode (nats args 19) (unhex (args.getD 19 "-"))
      | _ => "branch=unknown"
    some s!"{case}\t{op}\t{row}"
  | _ => none

end XcdrOracle

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop (fuel : Nat) : IO Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let line ← stdin.getLine
      if line.isEmpty then pure () else
        match XcdrOracle.run (String.ofList (line.toList.filter fun c => c != (Char.ofNat 10) && c != (Char.ofNat 13))) with
        | some row => stdout.putStrLn row; loop fuel
        | none => loop fuel
  loop 10000000
