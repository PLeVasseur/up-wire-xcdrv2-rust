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

use up_wire_xcdrv2::XcdrV2Type;

#[derive(XcdrV2Type)]
struct UnsupportedDynamicFields {
    name: String,
    values: Vec<i32>,
    checksum: Option<u32>,
}

fn main() {}
