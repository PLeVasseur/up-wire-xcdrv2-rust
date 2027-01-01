-- SPDX-License-Identifier: Apache-2.0
-- [up_wire_xcdrv2]: external functions.
-- Filled from FunsExternal_Template.lean. Aeneas models `str` as its UTF-8
-- bytes (`Aeneas.Std.Str := Slice U8`), so `str::as_bytes` is the identity.
module
public import Aeneas
public import UpWireXcdrv2.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open UpWireXcdr2Core

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 515:4-515:41
    Name pattern: [core::str::{str}::as_bytes]
    Visibility: public -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.impl.as_bytes (s : Str) : Result (Slice Std.U8) := ok s
