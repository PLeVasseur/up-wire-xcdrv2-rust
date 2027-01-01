-- SPDX-License-Identifier: Apache-2.0
import UpWireXcdr2Core.Headline
import UpWireXcdr2Core.Witness

/-! Release root of the `up-wire-xcdrv2` proofs.

`UpWireXcdr2Core.Headline` states, for every Rust function of `up-wire-xcdrv2` (public,
crate-visible or private), every derived `PartialEq::eq` and `Clone`, `From<(&str, Xcdr2Primitive)>`,
`MemberViews::remaining`, and the `up_core::WireCodec` adapter (`Xcdr2Codec` / `Xcdr2BodyBuf`),
that the extracted Aeneas function returns successfully (no panic, overflow or divergence) and
satisfies its full postcondition against live `up-spec-lean4` `v0.12.1` (`UPProtocol.Wires.XCDR2`,
`UPProtocol.Wires.Rpc.isPrivateId`, `UPProtocol.Wires.Serialized.Failure.status`), including
canonical encapsulation options (`frame[2] = 0`, `frame[3] < 4`) and zero alignment-gap and
trailing padding validation. It also proves the end-to-end scalar round-trip composition
`xcdr2_primitive_scalar_roundtrip` (and its monadic pipeline form
`xcdr2_primitive_scalar_roundtrip_bind`) across all eleven primitive kinds, plus the end-to-end
`up_core::WireCodec` round-trip `xcdr2_wire_codec_roundtrip_refines`.
`UpWireXcdr2Core.Witness` supplies concrete non-vacuity witnesses for every headline theorem. -/

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpWireXcdr2Contract.lean` directly from `UpWireXcdr2Core.Headline`, without
importing `UpWireXcdr2Contract` or introducing any `sorry` into `UpWireXcdr2CoreAllProofs`. -/
namespace UpWireXcdr2Contract

open Aeneas Aeneas.Std Result
open UPProtocol UPProtocol.Wires UPProtocol.Wires.XCDR2
open UpWireXcdr2Core

section PrimitiveHeader

theorem padding_refines (n : U64) :
    ∃ r, primitive.padding n = ok r ∧ r.val = padding n.val :=
  UpWireXcdr2Core.Headline.padding_refines n

theorem boolean_octets_refines (s : Slice U8) :
    ∃ r, primitive.boolean_octets s = ok r ∧
      r = (absBytes s).all (fun b => b == 0 || b == 1) :=
  UpWireXcdr2Core.Headline.boolean_octets_refines s

theorem zero_octets_refines (s : Slice U8) :
    ∃ r, primitive.zero_octets s = ok r ∧
      r = (absBytes s).all (fun b => b == 0) :=
  UpWireXcdr2Core.Headline.zero_octets_refines s

theorem xcdr2_field_admits_refines (f : primitive.Xcdr2Field) (bits : Slice U8) :
    ∃ r, primitive.Xcdr2Field.impl.admits f bits = ok r ∧
      r = (decide (Sized (absField f)) && validBits (absField f) (absBytes bits)) :=
  UpWireXcdr2Core.Headline.xcdr2_field_admits_refines f bits

theorem xcdr2_encoded_new_refines (n : U64) :
    ∃ r, primitive.Xcdr2Encoded.impl.new n = ok r ∧
      match r with
      | none => 2 ^ 32 ≤ n.val
      | some e => e.delimiter = n ∧ EncodedOK e :=
  UpWireXcdr2Core.Headline.xcdr2_encoded_new_refines n

theorem xcdr2_encoded_header_refines (e : primitive.Xcdr2Encoded) :
    ∃ a, primitive.Xcdr2Encoded.impl.header e = ok a ∧
      octets a.val = headerOctets e.delimiter.val ∧
      ∀ body : Bytes, body.length = e.delimiter.val → octets a.val = (frame body).take 8 :=
  UpWireXcdr2Core.Headline.xcdr2_encoded_header_refines e

theorem xcdr2_encoded_length_refines (e : primitive.Xcdr2Encoded) (h : EncodedOK e) :
    ∃ r, primitive.Xcdr2Encoded.impl.length e = ok r ∧
      r.val = 8 + e.delimiter.val + padding e.delimiter.val ∧
      ∀ body : Bytes, body.length = e.delimiter.val → r.val = (frame body).length :=
  UpWireXcdr2Core.Headline.xcdr2_encoded_length_refines e h

end PrimitiveHeader

section BoundsSetup

theorem body_length_refines (fields : Slice primitive.Xcdr2Field) (n : Usize)
    (hn : n.val ≤ fields.length) :
    ∃ r, bounds.body_length fields n = ok r ∧
      r.map (·.val) =
        if (∀ g ∈ absSchema (fields.val.take n.val), Sized g) ∧
            bodyLength 8 (absSchema (fields.val.take n.val)) < 2 ^ 32
        then some (bodyLength 8 (absSchema (fields.val.take n.val))) else none :=
  UpWireXcdr2Core.Headline.body_length_refines fields n hn

theorem size_class_new_refines (limits : bounds.CodecBounds)
    (fields : Slice primitive.Xcdr2Field) :
    ∃ r, bounds.SizeClass.impl.new limits fields = ok r ∧
      match r with
      | .Ok sc => validSchema limits.max_size.val (absSchema fields.val) = true ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = none ∧
          sc.delimiter.val = bodyLength 8 (absSchema fields.val) ∧
          sc.frame_length.val = extent (absSchema fields.val)
      | .Err e => validSchema limits.max_size.val (absSchema fields.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e :=
  UpWireXcdr2Core.Headline.size_class_new_refines limits fields

theorem xcdr2_wire_new_refines (limits : bounds.CodecBounds)
    (fields : Slice primitive.Xcdr2Field) :
    ∃ r, codec.Xcdr2Wire.impl.new limits fields = ok r ∧
      match r with
      | .Ok w => w.members = fields ∧ WireOK w limits.max_size.val ∧
          ready (single (absSchema fields.val) limits.max_size.val) = true
      | .Err e => ready (single (absSchema fields.val) limits.max_size.val) = false ∧
          setupRefusal limits.max_size.val (absSchema fields.val) = some e :=
  UpWireXcdr2Core.Headline.xcdr2_wire_new_refines limits fields

end BoundsSetup

section EncodeDecode

theorem xcdr2_encoder_encode_into_refines (e : codec.Xcdr2Encoder) (limit : Nat)
    (hw : WireOK e.wire limit) (values : Slice (Slice U8)) (out : Slice U8) :
    ∃ p, codec.Xcdr2Encoder.impl.encode_into e values out = ok p ∧
      match p.1 with
      | .Ok n => ∃ bytes,
          encode limit (absSchema e.wire.members.val) (absValue values.val) = some bytes ∧
          n.val = bytes.length ∧ bytes.length = extent (absSchema e.wire.members.val) ∧
          octets p.2.val = bytes ++ octets (out.val.drop bytes.length)
      | .Err .ValueCount =>
          (absSchema e.wire.members.val).length ≠ (absValue values.val).length ∧
          encode limit (absSchema e.wire.members.val) (absValue values.val) = none ∧ p.2 = out
      | .Err (.InvalidValue k) =>
          (absSchema e.wire.members.val).length = (absValue values.val).length ∧
          firstInvalid 0 (absSchema e.wire.members.val) (absValue values.val) = some k.val ∧
          encode limit (absSchema e.wire.members.val) (absValue values.val) = none ∧ p.2 = out
      | .Err .OutputTooSmall => (∃ bytes, encode limit (absSchema e.wire.members.val)
            (absValue values.val) = some bytes ∧ out.length < bytes.length) ∧ p.2 = out
      | .Err _ => False :=
  UpWireXcdr2Core.Headline.xcdr2_encoder_encode_into_refines e limit hw values out

theorem walk_body_scan_refines (fields : Slice primitive.Xcdr2Field) (body : Slice U8)
    (i : Usize) (c : U64) (hsz : ∀ g ∈ absSchema (fields.val.drop i.val), Sized g)
    (hc : c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) < 2 ^ 32)
    (hb : c.val + bodyLength (8 + c.val) (absSchema (fields.val.drop i.val)) ≤ body.length) :
    ∃ r, walk.walk codec.BodyScan.Insts.Up_wire_xcdrv2WalkMemberStepXcdr2Error ⟨fields, body⟩ i (Slice.len fields) c = ok r ∧
      match scanRefusal (8 + c.val) (absSchema (fields.val.drop i.val)) ((absBytes body).drop c.val) with
      | none => ∃ d, r = .Ok d
      | some e => r = .Err e :=
  UpWireXcdr2Core.Headline.walk_body_scan_refines fields body i c hsz hc hb

theorem xcdr2_decoder_decode_refines (d : codec.Xcdr2Decoder) (limit : Nat)
    (hw : WireOK d.wire limit) (frame : Slice U8) :
    ∃ r, codec.Xcdr2Decoder.impl.decode d frame = ok r ∧
      match r with
      | .Ok body => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = none ∧
          canonicalOptions (absBytes frame) ∧ zeroTrailer (absBytes frame) = true ∧
          body.wire = d.wire ∧ BodyOK body limit ∧
          absBytes body.octets = bodyBytes (absBytes frame) ∧
          decode (single (absSchema d.wire.members.val) limit) (absBytes frame) =
            some (memberViews body)
      | .Err e => decodeRefusal (absSchema d.wire.members.val) (absBytes frame) = some e ∧
          (canonicalOptions (absBytes frame) → zeroTrailer (absBytes frame) = true →
            zeroGaps 8 (absSchema d.wire.members.val) (bodyBytes (absBytes frame)) = true →
            decode (single (absSchema d.wire.members.val) limit) (absBytes frame) = none) :=
  UpWireXcdr2Core.Headline.xcdr2_decoder_decode_refines d limit hw frame

theorem decoded_body_as_bytes_refines (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit) :
    ∃ r, codec.DecodedBody.impl.as_bytes b = ok r ∧ r = b.octets ∧
      r.length = bodyLength 8 (absSchema b.wire.members.val) ∧
      scan 8 (absSchema b.wire.members.val) (absBytes r) = true ∧
      zeroGaps 8 (absSchema b.wire.members.val) (absBytes r) = true :=
  UpWireXcdr2Core.Headline.decoded_body_as_bytes_refines b limit hb

theorem decoded_body_member_refines (b : codec.DecodedBody) (limit : Nat) (hb : BodyOK b limit)
    (index : Usize) :
    ∃ r, codec.DecodedBody.impl.member b index = ok r ∧
      r.map absBytes = (extract 8 (absSchema b.wire.members.val).length
        (absSchema b.wire.members.val) (absBytes b.octets))[index.val]? :=
  UpWireXcdr2Core.Headline.decoded_body_member_refines b limit hb index

theorem member_views_next_member_refines (v : codec.MemberViews) (limit : Nat)
    (hv : ViewsOK v limit) :
    ∃ p, codec.MemberViews.impl.next_member v = ok p ∧
      p.1.map absBytes = (extract 8 (absSchema v.body.wire.members.val).length
        (absSchema v.body.wire.members.val) (absBytes v.body.octets))[v.index.val]? ∧
      p.2.body = v.body ∧ p.2.index.val = min (v.index.val + 1) v.body.wire.members.length ∧
      ViewsOK p.2 limit :=
  UpWireXcdr2Core.Headline.member_views_next_member_refines v limit hv

end EncodeDecode

section Scalar

theorem xcdr2_primitive_encode_scalar_refines (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_scalar k n = ok r ∧
      match r with
      | .Ok e => Legal (absKind k) n.val ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          element e = writeLE (width (absKind k)) n.val
      | .Err e => ¬ Legal (absKind k) n.val ∧ e = .OutOfRange :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_encode_scalar_refines k n

theorem xcdr2_primitive_decode_scalar_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_scalar k s = ok r ∧
      match r with
      | .Ok v => s.length = width (absKind k) ∧ Legal (absKind k) (readLE (absBytes s)) ∧
          v.val = readLE (absBytes s)
      | .Err .LengthMismatch => s.length ≠ width (absKind k)
      | .Err .OutOfRange => s.length = width (absKind k) ∧
          ¬ Legal (absKind k) (readLE (absBytes s))
      | .Err .KindMismatch => False :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_decode_scalar_refines k s

theorem xcdr2_primitive_scalar_roundtrip (k : primitive.Xcdr2Primitive) (n : U64)
    (hl : Legal (absKind k) n.val) :
    ∃ e s,
      scalar.Xcdr2Primitive.impl.encode_scalar k n = ok (.Ok e) ∧
      scalar.EncodedScalar.impl.as_bytes e = ok s ∧
      scalar.Xcdr2Primitive.impl.decode_scalar k s = ok (.Ok n) ∧
      s.length = width (absKind k) ∧
      absBytes s = writeLE (width (absKind k)) n.val ∧
      readLE (absBytes s) = n.val :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_scalar_roundtrip k n hl

theorem xcdr2_primitive_scalar_roundtrip_bind (k : primitive.Xcdr2Primitive) (n : U64)
    (hl : Legal (absKind k) n.val) :
    (do
      let enc ← scalar.Xcdr2Primitive.impl.encode_scalar k n
      match enc with
      | core.result.Result.Ok e =>
        let s ← scalar.EncodedScalar.impl.as_bytes e
        scalar.Xcdr2Primitive.impl.decode_scalar k s
      | core.result.Result.Err err => ok (core.result.Result.Err err)) =
      ok (core.result.Result.Ok n) ∧
    readLE (writeLE (width (absKind k)) n.val) = n.val :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_scalar_roundtrip_bind k n hl

theorem xcdr2_primitive_encode_signed_refines (k : primitive.Xcdr2Primitive) (v : I64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_signed k v = ok r ∧
      match r with
      | .Ok e => Signed (absKind k) = true ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          ∃ x : Scalar (absKind k), signed x = v.val ∧
            element e = writeLE (width (absKind k)) x.bits.toNat
      | .Err .KindMismatch => Signed (absKind k) = false
      | .Err .OutOfRange => Signed (absKind k) = true ∧
          ¬ ∃ x : Scalar (absKind k), signed x = v.val
      | .Err .LengthMismatch => False :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_encode_signed_refines k v

theorem xcdr2_primitive_decode_signed_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_signed k s = ok r ∧
      match r with
      | .Ok v => Signed (absKind k) = true ∧ s.length = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = readLE (absBytes s) ∧ v.val = signed x
      | .Err .KindMismatch => Signed (absKind k) = false
      | .Err .LengthMismatch => Signed (absKind k) = true ∧ s.length ≠ width (absKind k)
      | .Err .OutOfRange => False :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_decode_signed_refines k s

theorem xcdr2_primitive_encode_unsigned_refines (k : primitive.Xcdr2Primitive) (n : U64) :
    ∃ r, scalar.Xcdr2Primitive.impl.encode_unsigned k n = ok r ∧
      match r with
      | .Ok e => Unsigned (absKind k) = true ∧ ScalarOK e ∧ e.width.val = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = n.val ∧
            element e = writeLE (width (absKind k)) n.val
      | .Err .KindMismatch => Unsigned (absKind k) = false
      | .Err .OutOfRange => Unsigned (absKind k) = true ∧
          ¬ ∃ x : Scalar (absKind k), x.bits.toNat = n.val
      | .Err .LengthMismatch => False :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_encode_unsigned_refines k n

theorem xcdr2_primitive_decode_unsigned_refines (k : primitive.Xcdr2Primitive) (s : Slice U8) :
    ∃ r, scalar.Xcdr2Primitive.impl.decode_unsigned k s = ok r ∧
      match r with
      | .Ok v => Unsigned (absKind k) = true ∧ s.length = width (absKind k) ∧
          ∃ x : Scalar (absKind k), x.bits.toNat = readLE (absBytes s) ∧ v.val = x.bits.toNat
      | .Err .KindMismatch => Unsigned (absKind k) = false
      | .Err .LengthMismatch => Unsigned (absKind k) = true ∧ s.length ≠ width (absKind k)
      | .Err .OutOfRange => False :=
  UpWireXcdr2Core.Headline.xcdr2_primitive_decode_unsigned_refines k s

end Scalar

section WireCodecAdapter

theorem xcdr2_error_to_status_code_refines (e : codec.Xcdr2Error) :
    ∃ r, codec.Xcdr2Error.impl.to_status_code e = ok r ∧
      r.raw.val = ((absErrorFailure e).status.toNat : Int) ∧ r.raw ≠ 0#i32 :=
  UpWireXcdr2Core.Headline.xcdr2_error_to_status_code_refines e

theorem xcdr2_codec_new_refines (MAX_BODY : Usize) (wire : codec.Xcdr2Wire)
    (format : up_core.frame.WireFormatId) (limit : Nat) (hw : WireOK wire limit) :
    ∃ r, codec.Xcdr2Codec.impl.new MAX_BODY wire format = ok r ∧
      match r with
      | .Ok c => c.wire = wire ∧ c.format = format ∧ CodecOK c limit ∧
          Rpc.isPrivateId format.val = true ∧
          bodyLength 8 (absSchema wire.members.val) ≤ MAX_BODY.val
      | .Err code => code.raw ≠ 0#i32 ∧
          if Rpc.isPrivateId format.val = false then
            code.raw.val = (UCode.invalidArgument.toNat : Int)
          else
            MAX_BODY.val < bodyLength 8 (absSchema wire.members.val) ∧
            code.raw.val = (UCode.outOfRange.toNat : Int) :=
  UpWireXcdr2Core.Headline.xcdr2_codec_new_refines MAX_BODY wire format limit hw

theorem xcdr2_codec_pack_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (values : Slice (Slice U8))
    (out : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ p, codec.Xcdr2Codec.impl.pack c values out = ok p ∧
      match p.1 with
      | .Ok () =>
          wellFormed (absSchema c.wire.members.val) (absValue values.val) = true ∧
          BodyBufOK p.2 ∧
          p.2.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          activeBytes p.2 = pack 8 (absSchema c.wire.members.val) (absValue values.val) ∧
          octets p.2.bytes.val = pack 8 (absSchema c.wire.members.val) (absValue values.val) ++
            List.replicate (MAX_BODY.val - bodyLength 8 (absSchema c.wire.members.val)) 0
      | .Err .ValueCount =>
          (absSchema c.wire.members.val).length ≠ (absValue values.val).length ∧ p.2 = out
      | .Err (.InvalidValue k) =>
          (absSchema c.wire.members.val).length = (absValue values.val).length ∧
          firstInvalid 0 (absSchema c.wire.members.val) (absValue values.val) = some k.val ∧ p.2 = out
      | .Err _ => False :=
  UpWireXcdr2Core.Headline.xcdr2_codec_pack_refines c limit hc values out

theorem xcdr2_codec_view_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (body : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ r, codec.Xcdr2Codec.impl.view c body = ok r ∧
      match r with
      | .Ok db =>
          BodyBufOK body ∧
          body.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          db.wire = c.wire ∧ BodyOK db limit ∧
          absBytes db.octets = activeBytes body ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes body) = none
      | .Err .LengthMismatch =>
          body.len.val ≠ bodyLength 8 (absSchema c.wire.members.val) ∨ MAX_BODY.val < body.len.val
      | .Err e =>
          BodyBufOK body ∧
          body.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes body) = some e :=
  UpWireXcdr2Core.Headline.xcdr2_codec_view_refines c limit hc body

theorem wire_codec_wire_format_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) :
    ∃ r, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).wire_format c = ok r ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.wire_format c = ok r ∧
      r = c.format ∧ Rpc.isPrivateId r.val = true :=
  UpWireXcdr2Core.Headline.wire_codec_wire_format_refines c limit hc

theorem wire_codec_encode_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (msg : codec.Xcdr2BodyBuf MAX_BODY) (out : Slice U8) :
    ∃ p, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).encode c msg out = ok p ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode c msg out = ok p ∧
      p.2.length = out.length ∧
      match p.1 with
      | .Ok n =>
          BodyBufOK msg ∧
          msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none ∧
          n.val = extent (absSchema c.wire.members.val) ∧
          n.val = (frame (activeBytes msg)).length ∧
          octets p.2.val = frame (activeBytes msg) ++ octets (out.val.drop n.val)
      | .Err code =>
          code.raw ≠ 0#i32 ∧ p.2 = out ∧
          ((BodyBufOK msg ∧ msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
              scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none) →
            out.length < extent (absSchema c.wire.members.val) ∧
            code.raw.val = (UCode.outOfRange.toNat : Int)) ∧
          (¬ (BodyBufOK msg ∧ msg.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
              scanRefusal 8 (absSchema c.wire.members.val) (activeBytes msg) = none) →
            code.raw.val = (UCode.invalidArgument.toNat : Int)) :=
  UpWireXcdr2Core.Headline.wire_codec_encode_refines c limit hc msg out

theorem wire_codec_decode_into_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (bytes : Slice U8) (out : codec.Xcdr2BodyBuf MAX_BODY) :
    ∃ p, (codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf MAX_BODY).decode_into c bytes out = ok p ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into c bytes out = ok p ∧
      match p.1 with
      | .Ok () =>
          decodeRefusal (absSchema c.wire.members.val) (absBytes bytes) = none ∧
          canonicalOptions (absBytes bytes) ∧ zeroTrailer (absBytes bytes) = true ∧
          BodyBufOK p.2 ∧
          p.2.len.val = bodyLength 8 (absSchema c.wire.members.val) ∧
          activeBytes p.2 = bodyBytes (absBytes bytes) ∧
          octets p.2.bytes.val = bodyBytes (absBytes bytes) ++
            List.replicate (MAX_BODY.val - bodyLength 8 (absSchema c.wire.members.val)) 0 ∧
          decode (single (absSchema c.wire.members.val) limit) (absBytes bytes) =
            some (extract 8 (absSchema c.wire.members.val).length
              (absSchema c.wire.members.val) (bodyBytes (absBytes bytes)))
      | .Err code =>
          code.raw ≠ 0#i32 ∧ p.2 = out ∧
          code.raw.val = (UCode.invalidArgument.toNat : Int) ∧
          (∃ e, decodeRefusal (absSchema c.wire.members.val) (absBytes bytes) = some e) ∧
          (canonicalOptions (absBytes bytes) → zeroTrailer (absBytes bytes) = true →
            zeroGaps 8 (absSchema c.wire.members.val) (bodyBytes (absBytes bytes)) = true →
            decode (single (absSchema c.wire.members.val) limit) (absBytes bytes) = none) :=
  UpWireXcdr2Core.Headline.wire_codec_decode_into_refines c limit hc bytes out

theorem xcdr2_wire_codec_roundtrip_refines {MAX_BODY : Usize} (c : codec.Xcdr2Codec MAX_BODY)
    (limit : Nat) (hc : CodecOK c limit) (values : Slice (Slice U8))
    (buf0 buf1 : codec.Xcdr2BodyBuf MAX_BODY) (out : Slice U8)
    (hwf : wellFormed (absSchema c.wire.members.val) (absValue values.val) = true)
    (hout : extent (absSchema c.wire.members.val) ≤ out.length) :
    ∃ packed written wireBuf decoded db,
      codec.Xcdr2Codec.impl.pack c values buf0 = ok (.Ok (), packed) ∧
      codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.encode c packed out =
        ok (.Ok written, wireBuf) ∧
      written.val = extent (absSchema c.wire.members.val) ∧
      octets (wireBuf.val.take written.val) =
        frame (pack 8 (absSchema c.wire.members.val) (absValue values.val)) ∧
      encode limit (absSchema c.wire.members.val) (absValue values.val) =
        some (octets (wireBuf.val.take written.val)) ∧
      ∀ frameSlice : Slice U8, frameSlice.val = wireBuf.val.take written.val →
        codec.Xcdr2Codec.Insts.Up_coreWireWireCodecXcdr2BodyBuf.decode_into c frameSlice buf1 =
          ok (.Ok (), decoded) ∧
        decoded = packed ∧
        codec.Xcdr2Codec.impl.view c decoded = ok (.Ok db) ∧
        decode (single (absSchema c.wire.members.val) limit) (absBytes frameSlice) =
          some (memberViews db) :=
  UpWireXcdr2Core.Headline.xcdr2_wire_codec_roundtrip_refines c limit hc values buf0 buf1 out hwf hout

end WireCodecAdapter

end UpWireXcdr2Contract
