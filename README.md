# Regula

[![Gate](https://github.com/rbeauchamp/regula/actions/workflows/gate.yml/badge.svg)](https://github.com/rbeauchamp/regula/actions/workflows/gate.yml) [![Latest Release](https://img.shields.io/github/v/release/rbeauchamp/regula)](https://github.com/rbeauchamp/regula/releases/latest) [![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/rbeauchamp/regula/badge)](https://scorecard.dev/viewer/?uri=github.com/rbeauchamp/regula) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE) [![Lean 4](https://img.shields.io/badge/Lean-4-blue)](lean-toolchain)

When you use coding agents to write Lean 4 software and proofs, a passing build does not guarantee verified code: unfinished proofs, custom axioms, compiler-trusted tactics, partial or unsafe definitions, hidden panics, or unproved compiled-code replacements can still slip through. Regula is a Lean 4 linter whose rules are formally proved exact in Lean 4 itself, giving you and your coding agents concrete remediation guidance whenever a loophole appears.

## Overview

In Lean 4, proofs are erased at compile time so binaries run executable definitions directly, meaning sound proofs checked once at build time add no runtime proof search when nothing undermines the boundary between proof and compiled program. Regula ships twelve formally proved checks with actionable fix guidance and a published [engineering standard](STANDARD.md) as the foundation for broader planned design and architecture rules (see [project intent and constraints](INTENT.md) for purpose and governing principles, and the [full specification and reference](SPEC.md) for all modes, check details, and trust boundaries):

- **Proof soundness and totality:** Replays the claim's dependency cone in an empty kernel and catches unfinished proofs, custom or disallowed axioms, compiler-trusted proofs, partial or unsafe definitions, imperative loops, and partial fixpoints.
- **Compiled code, runtime safety, and module hygiene:** Catches unproved compiled-code replacements, initialization functions on claimed definitions, foreign compiler-simplification entries, hidden runtime panics, files missing explicit module boundaries, and unused direct imports (with an optional closed-schema allowlist for explicitly justified module-hygiene exceptions).
- **Fail-closed verdicts with clear limits:** Every rule finding prints concrete remediation guidance, and an isolated full-gate mode checks standalone libraries before anything compiles. No checker can confirm that a theorem statement matches what you meant, so theorem statements stay yours to read.

## Quick Install

Pin `leanprover/lean4:v4.37.1` in `lean-toolchain` and add Regula to `lakefile.toml`, replacing `<latest-release-tag>` with the current tag from [GitHub Releases](https://github.com/rbeauchamp/regula/releases/latest) (or replace `git` and `rev` with `path = "/path/to/regula"` when testing an unreleased checkout; current published releases default omitted `lintDriverArgs` to `standard-logical` and provide SHA-256-verified prebuilt release binaries, while archived releases use their own tag from [the release history](https://github.com/rbeauchamp/regula/releases) and earlier releases require an explicit profile argument such as `lintDriverArgs = ["standard-logical"]` and building from source):

```toml
name = "demo"
defaultTargets = ["Demo"]
lintDriver = "regula/lint"

[[require]]
name = "regula"
git = "https://github.com/rbeauchamp/regula"
rev = "<latest-release-tag>"

[[lean_lib]]
name = "Demo"
```

### Updating

Check [the release history](https://github.com/rbeauchamp/regula/releases) for upgrade notes and older-Lean pins, update `rev` in `lakefile.toml` to `<latest-release-tag>`, and run `lake update regula`.

## Usage

From your project directory, with no Lake options and `REGULA_FULL`, `REGULA_PROOF`, `REGULA_SHARD`, and `REGULA_RECEIPT_OUT` unset, update, build, and lint in order on one build (defaulting to the `standard-logical` profile when `lintDriverArgs` is omitted):

```sh
lake update regula &&
  lake build --wfail &&
  lake lint
```

Exit codes are `0` (`pass`), `1` (`fail`), and `2` (`incomplete`), with concrete `fix:` guidance beneath each rule finding. This in-tree proof verdict holds only for projects placing no file or code aimed at the checker or toolchain; for a worked example, explicit profiles, SHA-256-verified prebuilt release binaries, out-of-tree checking, sharded runs, or the isolated full gate, see [SPEC.md](SPEC.md).

## Learn More & License

- Project intent, purpose, simplicity constraint, and Radical Simplicity: [INTENT.md](INTENT.md)
- Full reference, execution modes, check catalog, trust boundaries, and codebase examples: [SPEC.md](SPEC.md)
- Lean 4 engineering standard and enforcement status: [STANDARD.md](STANDARD.md)
- Formal specification, proofs, trusted base, and owner confirmations: [specification/README.md](specification/README.md) · [specification/confirmation.md](specification/confirmation.md)
- Contributing, local gate, and documentation ownership: [CONTRIBUTING.md](CONTRIBUTING.md)
- Security & conduct: [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
