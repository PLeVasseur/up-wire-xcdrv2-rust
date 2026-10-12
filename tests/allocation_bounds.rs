/********************************************************************************
 * Copyright (c) 2026 Contributors to the Eclipse Foundation
 *
 * See the NOTICE file(s) distributed with this work for additional
 * information regarding copyright ownership.
 *
 * This program and the accompanying materials are made available under the
 * terms of the Apache License Version 2.0 which is available at
 * https://www.apache.org/licenses/LICENSE-2.0
 *
 * SPDX-License-Identifier: Apache-2.0
 ********************************************************************************/

//! Fixed-array helpers reject truncated input before reserving output storage.
#[path = "support/allocation_counter.rs"]
mod allocation_counter;
use up_wire_xcdrv2::{XcdrV2Decoder, XcdrV2Field};

#[test]
fn fixed_array_reserve_is_justified_by_remaining_bytes() {
    let input = [0_u8; 4];
    let mut decoder = XcdrV2Decoder::new(&input, input.len()).unwrap();
    let mut rejected = false;
    let stats = allocation_counter::measure(|| {
        let result = <[u32; 32_768] as XcdrV2Field>::decode_field(&mut decoder);
        rejected = result.is_err();
        drop(result);
    });
    eprintln!(
        "input={} total={} peak={} count={}",
        input.len(),
        stats.bytes_total,
        stats.bytes_max,
        stats.count_total
    );
    assert!(rejected);
    assert!(
        stats.bytes_total <= 4096,
        "array allocated before proving its input: {stats:?}"
    );
    assert!(stats.bytes_max <= 4096);
}

#[test]
fn aligned_array_extent_includes_padding_before_reserve() {
    // After a one-byte field, two u32 values require three alignment bytes.
    let input = [0_u8; 11];
    let mut decoder = XcdrV2Decoder::new(&input, input.len()).unwrap();
    u8::decode_field(&mut decoder).unwrap();
    let stats = allocation_counter::measure(|| {
        assert!(<[u32; 2]>::decode_field(&mut decoder).is_err());
    });
    assert!(stats.bytes_total <= 4096);
    assert!(stats.bytes_max <= 4096);
}

#[test]
fn exact_aligned_and_empty_arrays_remain_valid() {
    let input = [0_u8; 12];
    let mut decoder = XcdrV2Decoder::new(&input, input.len()).unwrap();
    u8::decode_field(&mut decoder).unwrap();
    let stats = allocation_counter::measure(|| {
        assert_eq!(<[u32; 2]>::decode_field(&mut decoder).unwrap(), [0; 2]);
        assert_eq!(<[u64; 0]>::decode_field(&mut decoder).unwrap(), []);
    });
    decoder.finish().unwrap();
    assert_eq!(stats.bytes_total, 8);
    assert_eq!(stats.bytes_max, 8);
}

#[test]
#[allow(deprecated)]
fn typed_encoding_and_compatibility_alias_agree() {
    use up_rust::PayloadCodecIdentity;
    use up_wire_xcdrv2::{XcdrV2Wire, XCDR_V2_ENCODING_ID, XCDR_V2_PAYLOAD_ENCODING};
    assert_eq!(XCDR_V2_PAYLOAD_ENCODING.id(), 0xF001);
    assert_eq!(XCDR_V2_ENCODING_ID, XCDR_V2_PAYLOAD_ENCODING.id());
    assert_eq!(XcdrV2Wire::encoding(), XCDR_V2_PAYLOAD_ENCODING);
}
