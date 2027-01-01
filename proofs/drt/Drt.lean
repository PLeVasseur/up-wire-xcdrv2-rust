-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.Xcdr
import UPProtocol.Spec.Wires.Serialized

/-!
# Executable Lean 4 DRT Oracle (`up-wire-xcdrv2-drt`)

Standalone `lake exe` target outside `UpWireXcdr2CoreAllProofs` and `defaultTargets` (zero `IO` in
proof modules). Reads deterministic test vectors on stdin and emits one verdict line per vector
computed directly from live `UPProtocol.Spec.Wires.Xcdr` (`UPProtocol.Wires.XCDR2`),
`UPProtocol.Wires.Rpc.isPrivateId`, and `UPProtocol.Wires.Serialized.Failure.status`
(`up-spec-lean4` `v0.12.1`).
-/

open UPProtocol UPProtocol.Wires UPProtocol.Wires.XCDR2

namespace UpWireXcdrv2Drt

private def lengthLimit : Nat := 4294967296 -- 2^32
private def memberLimit : Nat := 268402688

private def bStr (b : Bool) : String := if b then "1" else "0"

private def parseNat (tok : String) : Except String Nat :=
  match tok.toNat? with
  | some n => .ok n
  | none => .error s!"invalid nat: {tok}"

private def parseInt (tok : String) : Except String Int :=
  match tok.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some n => .ok (-(n : Int))
    | none => .error s!"invalid int: {tok}"
  | _ =>
    match tok.toNat? with
    | some n => .ok (n : Int)
    | none => .error s!"invalid int: {tok}"

private def parseBool (tok : String) : Except String Bool :=
  match tok with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid bool: {tok}"

private def parsePrimitive (tok : String) : Except String Primitive := do
  let n ← parseNat tok
  match n with
  | 0 => .ok .i8
  | 1 => .ok .u8
  | 2 => .ok .i16
  | 3 => .ok .u16
  | 4 => .ok .i32
  | 5 => .ok .u32
  | 6 => .ok .i64
  | 7 => .ok .u64
  | 8 => .ok .f32
  | 9 => .ok .f64
  | 10 => .ok .boolean
  | _ => .error s!"invalid primitive code: {n}"

private def hexVal (c : Char) : Except String Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else if 65 ≤ n && n ≤ 70 then .ok (n - 55)
  else .error s!"invalid hex char: {c}"

private def parseHexLoop : List Char → Bytes → Except String Bytes
  | [], acc => .ok acc.reverse
  | [_], _ => .error "odd-length hex string"
  | c1 :: c2 :: rest, acc => do
    let hi ← hexVal c1
    let lo ← hexVal c2
    parseHexLoop rest (BitVec.ofNat 8 (hi * 16 + lo) :: acc)

private def parseHexBytes (tok : String) : Except String Bytes :=
  if tok == "-" then .ok []
  else parseHexLoop tok.toList []

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def fmtHexBytes (bs : Bytes) : String :=
  if bs.isEmpty then "-"
  else String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def fmtValList (vs : Value) : String :=
  if vs.isEmpty then "-"
  else String.intercalate "," (vs.map fmtHexBytes)

/-- Injective byte-to-String label mapping matching `absLabel` in `UpWireXcdr2Core.Common`. -/
private def bytesToLabel (bs : Bytes) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

private def isSigned : Primitive → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

private def isUnsigned : Primitive → Bool
  | .u8 | .u16 | .u32 | .u64 => true
  | _ => false

private def legalBits (k : Primitive) (n : Nat) : Bool :=
  decide (n < 2 ^ (8 * XCDR2.width k)) && (decide (k ≠ .boolean) || decide (n ≤ 1))

private def mkScalar? (k : Primitive) (n : Nat) : Option (XCDR2.Scalar k) :=
  if h1 : n < 2 ^ (8 * XCDR2.width k) then
    if h2 : k = .boolean → n ≤ 1 then
      some ⟨BitVec.ofNat (8 * XCDR2.width k) n, fun hk => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
        exact h2 hk⟩
    else none
  else none

private def fieldSized (f : Field) : Bool :=
  f.dimensions.all (fun d => decide (0 < d)) && decide (XCDR2.size f < lengthLimit)

private def parseToken (tokens : Array String) (idx : Nat) : Except String String :=
  match tokens[idx]? with
  | some s => .ok s
  | none => .error s!"unexpected end of tokens at index {idx}"

/-- Parse `<nfields>` followed by field specs:
`<labelHex> <kind> <mandatory:0|1> <ndims> <dim_0>..<dim_{ndims-1}> <hasDef:0|1> [<defHex>]`. -/
private def parseSchema (tokens : Array String) (start : Nat) : Except String (Schema × Nat) := do
  let nFields ← parseNat (← parseToken tokens start)
  let mut idx := start + 1
  let mut fields : List Field := []
  for _ in [:nFields] do
    let labelBytes ← parseHexBytes (← parseToken tokens idx)
    idx := idx + 1
    let kind ← parsePrimitive (← parseToken tokens idx)
    idx := idx + 1
    let mandatory ← parseBool (← parseToken tokens idx)
    idx := idx + 1
    let nDims ← parseNat (← parseToken tokens idx)
    idx := idx + 1
    let mut dims : List Nat := []
    for _ in [:nDims] do
      let d ← parseNat (← parseToken tokens idx)
      dims := dims ++ [d]
      idx := idx + 1
    let hasDef ← parseBool (← parseToken tokens idx)
    idx := idx + 1
    let defBits : Option Bytes ←
      if hasDef then
        let bs ← parseHexBytes (← parseToken tokens idx)
        idx := idx + 1
        pure (some bs)
      else
        pure none
    fields := fields ++ [⟨bytesToLabel labelBytes, kind, dims, mandatory, defBits⟩]
  return (fields, idx)

private def parseValueList (tokens : Array String) (start : Nat) : Except String (Value × Nat) := do
  let nVals ← parseNat (← parseToken tokens start)
  let mut idx := start + 1
  let mut vals : List Bytes := []
  for _ in [:nVals] do
    let bs ← parseHexBytes (← parseToken tokens idx)
    vals := vals ++ [bs]
    idx := idx + 1
  return (vals, idx)

private def memberRefusal : Schema → Option String
  | [] => none
  | f :: fs =>
    if f.dimensions.all (fun d => decide (0 < d)) == false then some "empty_dimension"
    else
      let defOk :=
        match f.defaultBits with
        | none => true
        | some bs => fieldSized f && XCDR2.validBits f bs
      if !defOk then some "invalid_default"
      else memberRefusal fs

private def hasDuplicates : List String → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicates xs

private def setupRefusal (limit : Nat) (s : Schema) : Option String :=
  if s.length > memberLimit then some "too_many_fields"
  else
    match memberRefusal s with
    | some err => some err
    | none =>
      let bl := XCDR2.bodyLength 8 s
      if bl ≥ lengthLimit then some "body_too_large"
      else if XCDR2.extent s > limit then some "exceeds_bound"
      else if hasDuplicates (s.map Field.name) then some "duplicate_name"
      else none

private def firstInvalid (k : Nat) : Schema → Value → Option Nat
  | f :: fs, b :: bs =>
    if fieldSized f && XCDR2.validBits f b then firstInvalid (k + 1) fs bs
    else some k
  | _, _ => none

private def canonicalOptions (bs : Bytes) : Bool :=
  ((bs.drop 2).headD 0) == 0 && ((bs.drop 3).headD 0).toNat < 4

private def zeroTrailer (bs : Bytes) : Bool :=
  (bs.drop (8 + XCDR2.delimiter bs)).all (fun b => b == 0)

private def zeroGaps (p : Nat) : Schema → Bytes → Bool
  | [], _ => true
  | f :: fs, bs =>
    let g := XCDR2.gap p f
    let step := g + XCDR2.size f
    (bs.take g).all (fun b => b == 0) && zeroGaps (p + step) fs (bs.drop step)

private def scanRefusal (p : Nat) : Schema → Bytes → Option String
  | [], _ => none
  | f :: fs, bs =>
    let g := XCDR2.gap p f
    let sz := XCDR2.size f
    let step := g + sz
    if !(bs.take g).all (fun b => b == 0) then some "non_zero_padding"
    else if !(decide (f.kind ≠ .boolean) || XCDR2.boolRun sz (bs.drop g)) then
      some "invalid_boolean"
    else scanRefusal (p + step) fs (bs.drop step)

private def decodeRefusal (s : Schema) (bs : Bytes) : Option String :=
  if bs.length < 8 then some "truncated"
  else if bs.take 2 != [0, 9] || !canonicalOptions bs then some "encapsulation"
  else if bs.length != 8 + XCDR2.delimiter bs + XCDR2.trailer bs then some "length_mismatch"
  else if bs.length % 4 != 0 then some "misaligned"
  else if XCDR2.bodyLength 8 s != XCDR2.delimiter bs then some "unknown_writer"
  else if !zeroTrailer bs then some "non_zero_padding"
  else scanRefusal 8 s (XCDR2.bodyBytes bs)

/-! ## Category 1: `prim` -/

private def evalPrim (tokens : Array String) : Except String String := do
  if tokens.size < 9 then throw s!"prim: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let kind ← parsePrimitive tokens[2]!
  let pos ← parseNat tokens[3]!
  let padLen ← parseNat tokens[4]!
  let bits ← parseNat tokens[5]!
  let encBodyLen ← parseNat tokens[6]!
  let nDims ← parseNat tokens[7]!
  let expected := 9 + nDims
  if tokens.size != expected then
    throw s!"prim {id}: expected {expected} tokens, got {tokens.size}"
  let mut dims : List Nat := []
  for i in [:nDims] do
    dims := dims ++ [← parseNat tokens[8 + i]!]
  let valBytes ← parseHexBytes tokens[8 + nDims]!

  let w := XCDR2.width kind
  let scalarField : Field := ⟨"f", kind, [], false, none⟩
  let g := XCDR2.gap pos scalarField
  if g != XCDR2.gap (8 + pos) scalarField then
    throw s!"prim {id}: gap invariance violated at pos={pos}"
  let p := XCDR2.padding padLen
  let adm := legalBits kind bits

  let encStr ←
    if encBodyLen < lengthLimit then
      let pad := XCDR2.padding encBodyLen
      let hdr : Bytes := 0 :: 9 :: 0 :: BitVec.ofNat 8 pad :: writeLE 4 encBodyLen
      let flen := 8 + encBodyLen + pad
      if encBodyLen ≤ 64 then
        let concrete := XCDR2.frame (List.replicate encBodyLen 0)
        if concrete.take 8 != hdr || concrete.length != flen then
          throw s!"prim {id}: frame header/length mismatch for encBodyLen={encBodyLen}"
      pure s!"ok:{fmtHexBytes hdr}:{encBodyLen}:{pad}:{flen}"
    else
      pure "none"

  let fld : Field := ⟨"f", kind, dims, false, none⟩
  let szOk := fieldSized fld
  let szStr := if szOk then toString (XCDR2.size fld) else "none"
  let fldAdm := szOk && XCDR2.validBits fld valBytes
  return s!"prim {id} {w} {g} {p} {bStr adm} {encStr} {szStr} {bStr fldAdm}"

/-! ## Category 2: `scalar` -/

private def evalScalar (tokens : Array String) : Except String String := do
  if tokens.size != 7 then throw s!"scalar: expected 7 tokens, got {tokens.size}"
  let id := tokens[1]!
  let kind ← parsePrimitive tokens[2]!
  let rawBits ← parseNat tokens[3]!
  let signedVal ← parseInt tokens[4]!
  let unsignedVal ← parseNat tokens[5]!
  let decBytes ← parseHexBytes tokens[6]!
  let w := XCDR2.width kind

  let encRaw ←
    match mkScalar? kind rawBits with
    | none => pure "err:out_of_range"
    | some sc =>
      let bs := writeLE w sc.bits.toNat
      if readLE bs != rawBits then
        throw s!"scalar {id}: writeLE/readLE round-trip failed for rawBits={rawBits}"
      pure s!"ok:{fmtHexBytes bs}"

  let decRaw :=
    if decBytes.length != w then "err:length_mismatch"
    else
      let v := readLE decBytes
      if legalBits kind v then s!"ok:{v}" else "err:out_of_range"

  let encSigned ←
    if !isSigned kind then pure "err:kind_mismatch"
    else
      let half : Int := ((2 ^ (8 * w - 1) : Nat) : Int)
      if signedVal < -half || signedVal > half - 1 then pure "err:out_of_range"
      else
        let modulus : Int := ((2 ^ (8 * w) : Nat) : Int)
        let u : Nat := (signedVal % modulus).toNat
        match mkScalar? kind u with
        | none => throw s!"scalar {id}: unexpected illegal signed scalar u={u}"
        | some sc =>
          if XCDR2.signed sc != signedVal then
            throw s!"scalar {id}: signed round-trip mismatch ({XCDR2.signed sc} != {signedVal})"
          pure s!"ok:{fmtHexBytes (writeLE w sc.bits.toNat)}"

  let decSigned ←
    if !isSigned kind then pure "err:kind_mismatch"
    else if decBytes.length != w then pure "err:length_mismatch"
    else
      let v := readLE decBytes
      match mkScalar? kind v with
      | none => throw s!"scalar {id}: unexpected illegal signed decode bits v={v}"
      | some sc => pure s!"ok:{XCDR2.signed sc}"

  let encUnsigned ←
    if !isUnsigned kind then pure "err:kind_mismatch"
    else
      match mkScalar? kind unsignedVal with
      | none => pure "err:out_of_range"
      | some sc => pure s!"ok:{fmtHexBytes (writeLE w sc.bits.toNat)}"

  let decUnsigned :=
    if !isUnsigned kind then "err:kind_mismatch"
    else if decBytes.length != w then "err:length_mismatch"
    else s!"ok:{readLE decBytes}"

  return s!"scalar {id} {encRaw} {decRaw} {encSigned} {decSigned} {encUnsigned} {decUnsigned}"

/-! ## Category 3: `schema` -/

private def evalSchema (tokens : Array String) : Except String String := do
  if tokens.size < 4 then throw s!"schema: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let maxSize ← parseNat tokens[2]!
  let (s, nextIdx) ← parseSchema tokens 3
  if nextIdx != tokens.size then
    throw s!"schema {id}: trailing tokens ({nextIdx} != {tokens.size})"

  let ep : Endpoint := ⟨s, [], maxSize⟩
  let valid := XCDR2.validSchema maxSize s
  let rd := XCDR2.ready ep
  if valid != rd then
    throw s!"schema {id}: validSchema ({valid}) != ready(single) ({rd})"

  match setupRefusal maxSize s with
  | some err =>
    if valid then throw s!"schema {id}: setupRefusal={err} but validSchema=true"
    return s!"schema {id} err:{err}"
  | none =>
    if !valid then throw s!"schema {id}: setupRefusal=none but validSchema=false"
    let bl := XCDR2.bodyLength 8 s
    let ext := XCDR2.extent s
    if ext != XCDR2.maxInput ep then
      throw s!"schema {id}: extent ({ext}) != maxInput ({XCDR2.maxInput ep})"
    return s!"schema {id} ok:{bl}:{ext}"

/-! ## Category 4: `rt` (encode + decode round-trip) -/

private def evalRt (tokens : Array String) : Except String String := do
  if tokens.size < 6 then throw s!"rt: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let maxSize ← parseNat tokens[2]!
  let outCap ← parseNat tokens[3]!
  let (s, valOff) ← parseSchema tokens 4
  let (vals, nextIdx) ← parseValueList tokens valOff
  if nextIdx != tokens.size then
    throw s!"rt {id}: trailing tokens ({nextIdx} != {tokens.size})"

  if !XCDR2.validSchema maxSize s then
    throw s!"rt {id}: expected valid schema"
  let ep : Endpoint := ⟨s, [], maxSize⟩
  let invCode := Serialized.Failure.unrepresentable.status.toNat
  let oorCode := Serialized.Failure.tooLarge.status.toNat

  if vals.length != s.length then
    if (XCDR2.encode maxSize s vals).isSome then
      throw s!"rt {id}: encode succeeded despite value count mismatch"
    return s!"rt {id} err:value_count:{invCode}"

  match firstInvalid 0 s vals with
  | some badIdx =>
    if (XCDR2.encode maxSize s vals).isSome then
      throw s!"rt {id}: encode succeeded despite invalid value at {badIdx}"
    return s!"rt {id} err:invalid_value:{badIdx}:{invCode}"
  | none =>
    let some frm := XCDR2.encode maxSize s vals
      | throw s!"rt {id}: expected XCDR2.encode = some"
    if outCap < frm.length then
      return s!"rt {id} err:output_too_small:{oorCode}"
    let some decoded := XCDR2.decode ep frm
      | throw s!"rt {id}: expected XCDR2.decode = some on encoded frame"
    let body := XCDR2.bodyBytes frm
    if decoded != XCDR2.extract 8 s.length s body then
      throw s!"rt {id}: decode output != extract output"
    return s!"rt {id} ok:{frm.length}:{fmtHexBytes frm}:{fmtHexBytes body}:{fmtValList decoded}"

/-! ## Category 5: `decode` (adversarial / malformed / canonical frames) -/

private def evalDecode (tokens : Array String) : Except String String := do
  if tokens.size < 5 then throw s!"decode: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let maxSize ← parseNat tokens[2]!
  let (s, frmOff) ← parseSchema tokens 3
  let frame ← parseHexBytes (← parseToken tokens frmOff)
  if frmOff + 1 != tokens.size then
    throw s!"decode {id}: trailing tokens ({frmOff + 1} != {tokens.size})"

  if !XCDR2.validSchema maxSize s then
    throw s!"decode {id}: expected valid schema"
  let ep : Endpoint := ⟨s, [], maxSize⟩
  let invCode := Serialized.Failure.invalidInput.status.toNat

  match decodeRefusal s frame with
  | some err =>
    if canonicalOptions frame && zeroTrailer frame && zeroGaps 8 s (XCDR2.bodyBytes frame) then
      if (XCDR2.decode ep frame).isSome then
        throw s!"decode {id}: spec accepted canonical zero-padded frame refused with {err}"
    return s!"decode {id} err:{err}:{invCode}"
  | none =>
    let some vals := XCDR2.decode ep frame
      | throw s!"decode {id}: decodeRefusal=none but XCDR2.decode=none"
    let body := XCDR2.bodyBytes frame
    return s!"decode {id} ok:{fmtHexBytes body}:{fmtValList vals}"

/-! ## Category 6: `codec` (`Xcdr2Codec` / `up_core::WireCodec` framing) -/

private def evalCodec (tokens : Array String) : Except String String := do
  if tokens.size < 8 then throw s!"codec: too few tokens ({tokens.size})"
  let id := tokens[1]!
  let maxSize ← parseNat tokens[2]!
  let maxBody ← parseNat tokens[3]!
  let fmtId ← parseNat tokens[4]!
  let outCap ← parseNat tokens[5]!
  let (s, valOff) ← parseSchema tokens 6
  let (vals, rxOff) ← parseValueList tokens valOff
  let rxFrame ← parseHexBytes (← parseToken tokens rxOff)
  if rxOff + 1 != tokens.size then
    throw s!"codec {id}: trailing tokens ({rxOff + 1} != {tokens.size})"

  if !XCDR2.validSchema maxSize s then
    throw s!"codec {id}: expected valid schema"
  let ep : Endpoint := ⟨s, [], maxSize⟩
  let bl := XCDR2.bodyLength 8 s
  let invCode := UCode.invalidArgument.toNat
  let oorCode := UCode.outOfRange.toNat

  if !Rpc.isPrivateId fmtId then
    return s!"codec {id} setup_err:{invCode}"
  if bl > maxBody then
    return s!"codec {id} setup_err:{oorCode}"

  let packEncStr ←
    if vals.length != s.length then
      pure s!"pack_err:value_count:{Serialized.Failure.unrepresentable.status.toNat}"
    else
      match firstInvalid 0 s vals with
      | some badIdx =>
        pure s!"pack_err:invalid_value:{badIdx}:{Serialized.Failure.unrepresentable.status.toNat}"
      | none =>
        let body := XCDR2.pack 8 s vals
        let frm := XCDR2.frame body
        if XCDR2.encode maxSize s vals != some frm then
          throw s!"codec {id}: frame(pack) != encode"
        if outCap < frm.length then
          pure s!"enc_err:{Serialized.Failure.tooLarge.status.toNat}"
        else
          pure s!"enc_ok:{frm.length}:{fmtHexBytes frm}"

  let emptyEncStr :=
    if bl != 0 then s!"err:{Serialized.Failure.invalidInput.status.toNat}"
    else if outCap < 8 then s!"err:{Serialized.Failure.tooLarge.status.toNat}"
    else "ok:8"

  let decStr ←
    match decodeRefusal s rxFrame with
    | some _ => pure s!"dec_err:{Serialized.Failure.invalidInput.status.toNat}"
    | none =>
      let some vals := XCDR2.decode ep rxFrame
        | throw s!"codec {id}: decodeRefusal=none but XCDR2.decode=none"
      pure s!"dec_ok:{fmtHexBytes (XCDR2.bodyBytes rxFrame)}:{fmtValList vals}"

  return s!"codec {id} ok:{fmtId} {packEncStr} {emptyEncStr} {decStr}"

private def evalLine (line : String) : Except String String := do
  let tokens := (line.splitOn " ").filter (!·.isEmpty) |>.toArray
  if tokens.isEmpty then throw "empty line"
  match tokens[0]! with
  | "prim" => evalPrim tokens
  | "scalar" => evalScalar tokens
  | "schema" => evalSchema tokens
  | "rt" => evalRt tokens
  | "decode" => evalDecode tokens
  | "codec" => evalCodec tokens
  | tag => throw s!"unknown vector kind: {tag}"

end UpWireXcdrv2Drt

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let mut lineNo : Nat := 0
  for raw in input.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := raw.trimAscii.toString
    if !trimmed.isEmpty then
      match UpWireXcdrv2Drt.evalLine trimmed with
      | .ok out => IO.println out
      | .error msg =>
        IO.eprintln s!"DRT_ORACLE_ERROR line {lineNo}: {msg}"
        return 1
  return 0
