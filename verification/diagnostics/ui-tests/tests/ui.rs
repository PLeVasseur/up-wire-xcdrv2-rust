// SPDX-License-Identifier: Apache-2.0
//! Compile-fail UI test runner (`trybuild`) for `up-wire-xcdrv2`.

#[test]
fn compile_fail_ui() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/ui/*.rs");
}
