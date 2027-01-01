// SPDX-License-Identifier: Apache-2.0
//! CLI runner for the `up-wire-protobuf-core` Rust-vs-Lean Differential Random Testing (DRT) oracle.

use std::path::PathBuf;
use std::process::ExitCode;

use up_wire_protobuf_diag_drt::{DEFAULT_SEED, default_oracle_path, run_full_drt};

fn parse_seed(val: &str) -> Result<u64, String> {
    if let Some(hex) = val.strip_prefix("0x").or_else(|| val.strip_prefix("0X")) {
        if hex.is_empty() || hex.starts_with('+') {
            return Err(format!("invalid hex --seed value '{val}'"));
        }
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex --seed value '{val}': {e}"))
    } else {
        val.parse::<u64>()
            .map_err(|e| format!("invalid --seed value '{val}': {e}"))
    }
}

fn parse_args() -> Result<(PathBuf, u64), String> {
    let mut oracle = default_oracle_path();
    let mut seed = DEFAULT_SEED;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--oracle" => {
                let val = args
                    .next()
                    .ok_or_else(|| "--oracle requires a path argument".to_owned())?;
                oracle = PathBuf::from(val);
            }
            "--seed" => {
                let val = args
                    .next()
                    .ok_or_else(|| "--seed requires a u64 argument".to_owned())?;
                seed = parse_seed(&val)?;
            }
            other => {
                return Err(format!(
                    "unknown argument '{other}' (supported: --oracle <PATH>, --seed <U64|0xHEX>)"
                ));
            }
        }
    }
    Ok((oracle, seed))
}

fn main() -> ExitCode {
    let (oracle, seed) = match parse_args() {
        Ok(v) => v,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };

    match run_full_drt(&oracle, seed) {
        Ok((report, live_neg)) => {
            println!(
                "DRT PASS: {}/{} vectors matched (0 divergences, seed=0x{seed:016x}); negative controls PASS (comparator=1/1, live_oracle={live_neg}/{live_neg})",
                report.matched, report.total
            );
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DEFAULT_SEED, parse_seed};

    #[test]
    fn parse_seed_accepts_decimal_and_hex_prefix() {
        assert_eq!(parse_seed("0"), Ok(0));
        assert_eq!(parse_seed("42"), Ok(42));
        assert_eq!(parse_seed("18446744073709551615"), Ok(u64::MAX));
        assert_eq!(parse_seed("0x0"), Ok(0));
        assert_eq!(parse_seed("0x555050524f544f42"), Ok(DEFAULT_SEED));
        assert_eq!(parse_seed("0Xdeadbeef"), Ok(0xdead_beef));
        assert_eq!(parse_seed("0xffffffffffffffff"), Ok(u64::MAX));

        for bad in [
            "",
            "0x",
            "0X",
            "0x+1",
            "0x10000000000000000",
            "0xzz",
            "-1",
            "not-a-seed",
        ] {
            assert!(
                parse_seed(bad).is_err(),
                "invalid seed '{bad}' must be rejected"
            );
        }
    }
}
