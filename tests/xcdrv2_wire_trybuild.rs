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

//! Compile-time acceptance and rejection of supported XCDRv2 derive shapes.

#[test]
fn xcdrv2_wire_trybuild() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/pass/supported_fixture.rs");
    tests.pass("tests/ui/pass/derived_fixed_fields.rs");
    tests.compile_fail("tests/ui/fail/unsupported_string_payload.rs");
    tests.compile_fail("tests/ui/fail/unsupported_dynamic_fields.rs");
    tests.compile_fail("tests/ui/fail/unsupported_enum_derive.rs");
    tests.compile_fail("tests/ui/fail/unsupported_tuple_struct_derive.rs");
}
