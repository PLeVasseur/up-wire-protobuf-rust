// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-wire-protobuf-core` Rust-vs-Lean DRT harness.

use up_wire_protobuf_diag_drt::{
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

    // Verify exact column-level corpus non-degeneracy across all 7 categories.
    let col_checks: &[(&str, &str, usize, &str)] = &[
        // varint: col 2=enc, 3=u64, 4=canon_u64, 5=var5, 6=u32, 7=canon_u32, 8=block, 9=tag, 10=skip
        ("varint enc 0", "varint ", 2, "1:00"),
        ("varint u64 none", "varint ", 3, "none"),
        ("varint canon_u64 none", "varint ", 4, "none"),
        ("varint var5 none", "varint ", 5, "none"),
        ("varint u32 malformed", "varint ", 6, "err:malformed"),
        ("varint u32 out_of_range", "varint ", 6, "err:out_of_range"),
        ("varint canon_u32 malformed", "varint ", 7, "err:malformed"),
        (
            "varint canon_u32 out_of_range",
            "varint ",
            7,
            "err:out_of_range",
        ),
        ("varint block none", "varint ", 8, "none"),
        ("varint tag none", "varint ", 9, "none"),
        ("varint skip malformed", "varint ", 10, "err:malformed"),
        (
            "varint skip depth_exceeded",
            "varint ",
            10,
            "err:depth_exceeded",
        ),
        // uuid: col 2=enc, 3=dec, 4=dec_v7, 5=codec_enc, 6=codec_dec
        ("uuid enc nil", "uuid ", 2, "ok:0:-"),
        (
            "uuid enc output_too_small",
            "uuid ",
            2,
            "err:output_too_small",
        ),
        ("uuid dec malformed", "uuid ", 3, "err:malformed"),
        ("uuid dec depth_exceeded", "uuid ", 3, "err:depth_exceeded"),
        ("uuid dec_v7 invalid_uuid", "uuid ", 4, "err:invalid_uuid"),
        ("uuid dec_v7 malformed", "uuid ", 4, "err:malformed"),
        (
            "uuid dec_v7 depth_exceeded",
            "uuid ",
            4,
            "err:depth_exceeded",
        ),
        ("uuid codec_enc invalid_arg", "uuid ", 5, "err:3"),
        ("uuid codec_enc resource_exhausted", "uuid ", 5, "err:8"),
        ("uuid codec_dec invalid_arg", "uuid ", 6, "err:3"),
        ("uuid codec_dec resource_exhausted", "uuid ", 6, "err:8"),
        // status: col 2=enc, 3=dec, 4=codec_enc, 5=codec_dec
        ("status enc empty", "status ", 2, "ok:0:-"),
        (
            "status enc output_too_small",
            "status ",
            2,
            "err:output_too_small",
        ),
        (
            "status enc invalid_detail idx 0 malformed",
            "status ",
            2,
            "err:invalid_detail:0:malformed",
        ),
        (
            "status enc invalid_detail idx 1 malformed",
            "status ",
            2,
            "err:invalid_detail:1:malformed",
        ),
        (
            "status enc invalid_detail idx 0 depth_exceeded",
            "status ",
            2,
            "err:invalid_detail:0:depth_exceeded",
        ),
        ("status dec malformed", "status ", 3, "err:malformed"),
        ("status dec out_of_range", "status ", 3, "err:out_of_range"),
        (
            "status dec depth_exceeded",
            "status ",
            3,
            "err:depth_exceeded",
        ),
        ("status codec_enc owned_err:8", "status ", 4, "owned_err:8"),
        ("status codec_enc err:8", "status ", 4, "err:8"),
        ("status codec_dec err:3", "status ", 5, "err:3"),
        ("status codec_dec err:8", "status ", 5, "err:8"),
        ("status codec_dec err:11", "status ", 5, "err:11"),
        // uuri_current: col 2=enc, 3=dec, 4=codec_enc, 5=codec_dec
        ("uuri_current enc empty", "uuri_current ", 2, "ok:0:-"),
        (
            "uuri_current enc output_too_small",
            "uuri_current ",
            2,
            "err:output_too_small",
        ),
        (
            "uuri_current dec malformed",
            "uuri_current ",
            3,
            "err:malformed",
        ),
        (
            "uuri_current dec out_of_range",
            "uuri_current ",
            3,
            "err:out_of_range",
        ),
        (
            "uuri_current dec depth_exceeded",
            "uuri_current ",
            3,
            "err:depth_exceeded",
        ),
        (
            "uuri_current dec authority_too_long",
            "uuri_current ",
            3,
            "err:authority_too_long",
        ),
        ("uuri_current codec_enc err:8", "uuri_current ", 4, "err:8"),
        ("uuri_current codec_dec err:3", "uuri_current ", 5, "err:3"),
        ("uuri_current codec_dec err:8", "uuri_current ", 5, "err:8"),
        (
            "uuri_current codec_dec err:11",
            "uuri_current ",
            5,
            "err:11",
        ),
        // uuri_packed_adapter: col 2=dec, 3=codec_enc, 4=codec_dec
        (
            "uuri_packed dec malformed",
            "uuri_packed_adapter ",
            2,
            "err:malformed",
        ),
        (
            "uuri_packed dec out_of_range",
            "uuri_packed_adapter ",
            2,
            "err:out_of_range",
        ),
        (
            "uuri_packed dec depth_exceeded",
            "uuri_packed_adapter ",
            2,
            "err:depth_exceeded",
        ),
        (
            "uuri_packed dec authority_too_long",
            "uuri_packed_adapter ",
            2,
            "err:authority_too_long",
        ),
        (
            "uuri_packed codec_enc unimplemented",
            "uuri_packed_adapter ",
            3,
            "err:12",
        ),
        (
            "uuri_packed codec_dec err:3",
            "uuri_packed_adapter ",
            4,
            "err:3",
        ),
        (
            "uuri_packed codec_dec err:8",
            "uuri_packed_adapter ",
            4,
            "err:8",
        ),
        (
            "uuri_packed codec_dec err:11",
            "uuri_packed_adapter ",
            4,
            "err:11",
        ),
        // uattributes: col 2=enc, 3=dec, 4=codec_enc, 5=codec_dec
        ("uattributes enc empty", "uattributes ", 2, "ok:0:-"),
        (
            "uattributes enc invalid_utf8",
            "uattributes ",
            2,
            "err:invalid_utf8",
        ),
        (
            "uattributes enc output_too_small",
            "uattributes ",
            2,
            "err:output_too_small",
        ),
        (
            "uattributes dec malformed",
            "uattributes ",
            3,
            "err:malformed",
        ),
        (
            "uattributes dec out_of_range",
            "uattributes ",
            3,
            "err:out_of_range",
        ),
        (
            "uattributes dec depth_exceeded",
            "uattributes ",
            3,
            "err:depth_exceeded",
        ),
        (
            "uattributes dec authority_too_long",
            "uattributes ",
            3,
            "err:authority_too_long",
        ),
        (
            "uattributes codec_enc copy_err:8",
            "uattributes ",
            4,
            "copy_err:8",
        ),
        ("uattributes codec_enc err:3", "uattributes ", 4, "err:3"),
        ("uattributes codec_enc err:8", "uattributes ", 4, "err:8"),
        ("uattributes codec_enc err:12", "uattributes ", 4, "err:12"),
        ("uattributes codec_dec err:3", "uattributes ", 5, "err:3"),
        ("uattributes codec_dec err:8", "uattributes ", 5, "err:8"),
        ("uattributes codec_dec err:11", "uattributes ", 5, "err:11"),
        // umessage: col 2=enc, 3=dec, 4=codec_enc, 5=codec_dec
        ("umessage enc empty", "umessage ", 2, "ok:0:-"),
        (
            "umessage enc empty payload only",
            "umessage ",
            2,
            "ok:2:1200",
        ),
        (
            "umessage enc invalid_utf8",
            "umessage ",
            2,
            "err:invalid_utf8",
        ),
        (
            "umessage enc output_too_small",
            "umessage ",
            2,
            "err:output_too_small",
        ),
        ("umessage dec malformed", "umessage ", 3, "err:malformed"),
        (
            "umessage dec out_of_range",
            "umessage ",
            3,
            "err:out_of_range",
        ),
        (
            "umessage dec depth_exceeded",
            "umessage ",
            3,
            "err:depth_exceeded",
        ),
        (
            "umessage dec authority_too_long",
            "umessage ",
            3,
            "err:authority_too_long",
        ),
        (
            "umessage codec_enc copy_err:8",
            "umessage ",
            4,
            "copy_err:8",
        ),
        ("umessage codec_enc err:3", "umessage ", 4, "err:3"),
        ("umessage codec_enc err:8", "umessage ", 4, "err:8"),
        ("umessage codec_enc err:12", "umessage ", 4, "err:12"),
        ("umessage codec_dec err:3", "umessage ", 5, "err:3"),
        ("umessage codec_dec err:8", "umessage ", 5, "err:8"),
        ("umessage codec_dec err:11", "umessage ", 5, "err:11"),
    ];
    for &(label, prefix, col, expected) in col_checks {
        if !has_col(&corpus, prefix, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] == {expected})"
            ));
        }
    }

    let prefix_checks: &[(&str, &str, usize, &str)] = &[
        ("varint enc 10-byte", "varint ", 2, "10:"),
        ("varint u64 ok", "varint ", 3, "ok:"),
        ("varint canon_u64 ok", "varint ", 4, "ok:"),
        ("varint var5 ok", "varint ", 5, "ok:"),
        ("varint u32 ok", "varint ", 6, "ok:"),
        ("varint canon_u32 ok", "varint ", 7, "ok:"),
        ("varint block ok", "varint ", 8, "ok:"),
        ("varint tag ok", "varint ", 9, "ok:"),
        ("varint skip ok", "varint ", 10, "ok:"),
        ("uuid enc 18-byte", "uuid ", 2, "ok:18:"),
        ("uuid dec ok", "uuid ", 3, "ok:"),
        ("uuid dec_v7 ok", "uuid ", 4, "ok:"),
        ("uuid codec_enc ok", "uuid ", 5, "ok:2:18:"),
        ("uuid codec_dec ok", "uuid ", 6, "ok:"),
        ("status enc ok", "status ", 2, "ok:"),
        ("status dec ok", "status ", 3, "ok:"),
        ("status codec_enc ok", "status ", 4, "ok:"),
        ("status codec_dec ok", "status ", 5, "ok:"),
        ("uuri_current enc 146-byte", "uuri_current ", 2, "ok:146:"),
        ("uuri_current dec ok", "uuri_current ", 3, "ok:"),
        ("uuri_current codec_enc ok", "uuri_current ", 4, "ok:"),
        ("uuri_current codec_dec ok", "uuri_current ", 5, "ok:"),
        ("uuri_packed dec ok", "uuri_packed_adapter ", 2, "ok:"),
        ("uuri_packed codec_dec ok", "uuri_packed_adapter ", 4, "ok:"),
        ("uattributes enc ok", "uattributes ", 2, "ok:"),
        ("uattributes dec ok", "uattributes ", 3, "ok:"),
        ("uattributes codec_enc ok", "uattributes ", 4, "ok:"),
        ("uattributes codec_dec ok", "uattributes ", 5, "ok:"),
        ("umessage enc ok", "umessage ", 2, "ok:"),
        ("umessage dec ok", "umessage ", 3, "ok:"),
        ("umessage codec_enc ok", "umessage ", 4, "ok:"),
        ("umessage codec_dec ok", "umessage ", 5, "ok:"),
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
    let required = std::env::var("UP_WIRE_PROTOBUF_DRT_REQUIRE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    if !oracle.is_file() {
        let prefix = if required {
            "UP_WIRE_PROTOBUF_DRT_REQUIRE=1 but "
        } else {
            ""
        };
        return Err(format!(
            "{prefix}Lean oracle binary is missing at {} (build via `lake --no-cache --wfail build up-wire-protobuf-drt` in proofs/ or set UP_WIRE_PROTOBUF_DRT_BIN)",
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
