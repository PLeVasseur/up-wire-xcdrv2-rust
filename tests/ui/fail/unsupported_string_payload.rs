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

use up_rust::UWireEncode;
use up_wire_xcdrv2::XcdrV2Wire;

struct UnsupportedStringPayload {
    value: String,
}

fn needs_xcdrv2_encode<W>()
where
    W: UWireEncode<UnsupportedStringPayload>,
{
}

fn main() {
    needs_xcdrv2_encode::<XcdrV2Wire>();
}
