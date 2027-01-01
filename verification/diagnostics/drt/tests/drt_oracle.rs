// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-wire-xcdrv2` Rust-vs-Lean DRT harness.

use up_wire_xcdrv2_diag_drt::{
    DEFAULT_SEED, DrtCase, LIVE_NEGATIVE_CONTROLS, TOTAL_VECTORS, default_oracle_path,
    generate_corpus, run_full_drt, verify_comparator_negative_control,
};

fn has_col(corpus: &[DrtCase], prefix: &str, col: usize, expected: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(col) == Some(expected)
    })
}

fn has_col_prefix(corpus: &[DrtCase], prefix: &str, col: usize, expected_prefix: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.starts_with(expected_prefix))
    })
}

#[test]
fn drt_corpus_and_comparator_negative_control() -> Result<(), String> {
    let corpus = generate_corpus(DEFAULT_SEED)?;
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "expected {TOTAL_VECTORS} DRT vectors, got {}",
            corpus.len()
        ));
    }

    // Verify exact column-level corpus non-degeneracy across all 6 categories.
    let col_checks: &[(&str, &str, usize, &str)] = &[
        // prim: col 2=width, 3=gap, 4=padding, 5=admits, 6=encoded, 7=field_size, 8=field_admits
        ("prim width 1", "prim ", 2, "1"),
        ("prim width 2", "prim ", 2, "2"),
        ("prim width 4", "prim ", 2, "4"),
        ("prim width 8", "prim ", 2, "8"),
        ("prim gap 0", "prim ", 3, "0"),
        ("prim gap 1", "prim ", 3, "1"),
        ("prim gap 2", "prim ", 3, "2"),
        ("prim gap 3", "prim ", 3, "3"),
        ("prim pad 0", "prim ", 4, "0"),
        ("prim pad 1", "prim ", 4, "1"),
        ("prim pad 2", "prim ", 4, "2"),
        ("prim pad 3", "prim ", 4, "3"),
        ("prim admits=1", "prim ", 5, "1"),
        ("prim admits=0", "prim ", 5, "0"),
        ("prim encoded=none", "prim ", 6, "none"),
        ("prim field size=none", "prim ", 7, "none"),
        ("prim field admits=1", "prim ", 8, "1"),
        ("prim field admits=0", "prim ", 8, "0"),
        // scalar: col 2=enc_raw, 3=dec_raw, 4=enc_signed, 5=dec_signed, 6=enc_u, 7=dec_u
        (
            "scalar enc_raw out_of_range",
            "scalar ",
            2,
            "err:out_of_range",
        ),
        (
            "scalar dec_raw len_mismatch",
            "scalar ",
            3,
            "err:length_mismatch",
        ),
        (
            "scalar dec_raw out_of_range",
            "scalar ",
            3,
            "err:out_of_range",
        ),
        (
            "scalar enc_signed kind_mismatch",
            "scalar ",
            4,
            "err:kind_mismatch",
        ),
        (
            "scalar enc_signed out_of_range",
            "scalar ",
            4,
            "err:out_of_range",
        ),
        (
            "scalar dec_signed kind_mismatch",
            "scalar ",
            5,
            "err:kind_mismatch",
        ),
        (
            "scalar dec_signed len_mismatch",
            "scalar ",
            5,
            "err:length_mismatch",
        ),
        (
            "scalar enc_unsigned kind_mismatch",
            "scalar ",
            6,
            "err:kind_mismatch",
        ),
        (
            "scalar enc_unsigned out_of_range",
            "scalar ",
            6,
            "err:out_of_range",
        ),
        (
            "scalar dec_unsigned kind_mismatch",
            "scalar ",
            7,
            "err:kind_mismatch",
        ),
        (
            "scalar dec_unsigned len_mismatch",
            "scalar ",
            7,
            "err:length_mismatch",
        ),
        // schema: col 2=result
        ("schema empty ok", "schema ", 2, "ok:0:8"),
        (
            "schema empty_dimension",
            "schema ",
            2,
            "err:empty_dimension",
        ),
        (
            "schema invalid_default",
            "schema ",
            2,
            "err:invalid_default",
        ),
        ("schema body_too_large", "schema ", 2, "err:body_too_large"),
        ("schema exceeds_bound", "schema ", 2, "err:exceeds_bound"),
        ("schema duplicate_name", "schema ", 2, "err:duplicate_name"),
        // rt: col 2=result
        ("rt empty ok", "rt ", 2, "ok:8:0009000000000000:-:-"),
        ("rt value_count", "rt ", 2, "err:value_count:3"),
        ("rt invalid_value idx 0", "rt ", 2, "err:invalid_value:0:3"),
        ("rt invalid_value idx 1", "rt ", 2, "err:invalid_value:1:3"),
        ("rt output_too_small", "rt ", 2, "err:output_too_small:11"),
        // decode: col 2=result
        ("decode empty ok", "decode ", 2, "ok:-:-"),
        ("decode truncated", "decode ", 2, "err:truncated:3"),
        ("decode encapsulation", "decode ", 2, "err:encapsulation:3"),
        (
            "decode length_mismatch",
            "decode ",
            2,
            "err:length_mismatch:3",
        ),
        ("decode misaligned", "decode ", 2, "err:misaligned:3"),
        (
            "decode unknown_writer",
            "decode ",
            2,
            "err:unknown_writer:3",
        ),
        (
            "decode non_zero_padding",
            "decode ",
            2,
            "err:non_zero_padding:3",
        ),
        (
            "decode invalid_boolean",
            "decode ",
            2,
            "err:invalid_boolean:3",
        ),
        // codec: col 2=setup, 3=pack/enc, 4=empty_enc, 5=dec
        ("codec setup invalid_arg", "codec ", 2, "setup_err:3"),
        ("codec setup out_of_range", "codec ", 2, "setup_err:11"),
        (
            "codec pack value_count",
            "codec ",
            3,
            "pack_err:value_count:3",
        ),
        ("codec enc out_of_range", "codec ", 3, "enc_err:11"),
        ("codec empty_enc ok:8", "codec ", 4, "ok:8"),
        ("codec empty_enc err:3", "codec ", 4, "err:3"),
        ("codec empty_enc err:11", "codec ", 4, "err:11"),
        ("codec dec_err:3", "codec ", 5, "dec_err:3"),
    ];
    for &(label, prefix, col, expected) in col_checks {
        if !has_col(&corpus, prefix, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] == {expected})"
            ));
        }
    }

    let prefix_checks: &[(&str, &str, usize, &str)] = &[
        ("prim encoded ok", "prim ", 6, "ok:"),
        ("scalar enc_raw ok", "scalar ", 2, "ok:"),
        ("scalar dec_raw ok", "scalar ", 3, "ok:"),
        ("scalar enc_signed ok", "scalar ", 4, "ok:"),
        ("scalar dec_signed neg", "scalar ", 5, "ok:-"),
        ("scalar enc_unsigned ok", "scalar ", 6, "ok:"),
        ("scalar dec_unsigned ok", "scalar ", 7, "ok:"),
        ("schema nonempty ok", "schema ", 2, "ok:"),
        ("rt ok", "rt ", 2, "ok:"),
        ("decode ok", "decode ", 2, "ok:"),
        ("codec setup ok", "codec ", 2, "ok:"),
        (
            "codec pack invalid_value",
            "codec ",
            3,
            "pack_err:invalid_value:",
        ),
        ("codec enc_ok", "codec ", 3, "enc_ok:"),
        ("codec dec_ok", "codec ", 5, "dec_ok:"),
    ];
    for &(label, prefix, col, expected_prefix) in prefix_checks {
        if !has_col_prefix(&corpus, prefix, col, expected_prefix) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] starts with {expected_prefix})"
            ));
        }
    }

    verify_comparator_negative_control(&corpus)?;
    Ok(())
}

#[test]
#[ignore = "needs Lean oracle"]
fn drt_live_rust_vs_lean_oracle() -> Result<(), String> {
    let oracle = default_oracle_path();
    let required = std::env::var("UP_WIRE_XCDRV2_DRT_REQUIRE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    if !oracle.is_file() {
        if required {
            return Err(format!(
                "UP_WIRE_XCDRV2_DRT_REQUIRE=1 but Lean oracle binary is missing at {}",
                oracle.display()
            ));
        }
        return Err(format!(
            "Lean oracle binary is missing at {} (build proofs/ up-wire-xcdrv2-drt or set UP_WIRE_XCDRV2_DRT_BIN)",
            oracle.display()
        ));
    }

    let (report, live_neg) = run_full_drt(&oracle, DEFAULT_SEED)?;
    if report.matched != TOTAL_VECTORS
        || !report.divergences.is_empty()
        || live_neg != LIVE_NEGATIVE_CONTROLS
    {
        return Err(format!(
            "unexpected DRT summary: matched={}/{}, divergences={}, live_neg={live_neg}",
            report.matched,
            report.total,
            report.divergences.len()
        ));
    }
    Ok(())
}
