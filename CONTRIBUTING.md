# Contributing to Organon

We welcome contributions from systems biologists, physicists, formal-methods researchers, and AI/RLVR engineers.

## Core Design Law: Keep the TCB Minimal & Zero-Dependency

- `lean/src/OrganonKernel/` MUST remain free of external dependencies (`Mathlib`, `Physlib`), `Float`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `extern`, and `implemented_by`.
- Any proposal adding a new theorem family to `OrganonKernel` should open an RFC issue describing:
  1. The mathematical certificate payload in `.orgnc` (`crates/organon-cert`),
  2. The independent `< 1 ms` Rust/WASM micro-checker implementation,
  3. The pure Lean 4 `Init` soundness theorem and its impact on clean `lake build OrganonKernel` time.
- Continuous-analysis or Physlib integrations belong in `lean-bridge/`.

## Local Pre-PR Checklist

```bash
cd lean && lake build OrganonKernel OrganonDemos organon-audit-bin organon-daemon
cd ../lean-bridge && lake build OrganonBridge
cd ..
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo test -p organon-eval --test redteam -- --nocapture
cargo check -p organon-wasm --target wasm32-unknown-unknown
PYTHONPATH=python/organon_gym python3 python/organon_gym/tests/test_organon_gym.py
```

All pull requests are licensed under Apache-2.0.
