#!/usr/bin/env bash
set -euo pipefail
# Build 100% client-side Organon WebAssembly bundle into web/pkg/
cargo build --release -p organon-wasm --target wasm32-unknown-unknown
if command -v wasm-bindgen >/dev/null 2>&1; then
  wasm-bindgen --target web --out-dir web/pkg target/wasm32-unknown-unknown/release/organon_wasm.wasm
  echo "Built web/pkg/ via wasm-bindgen:"
  ls -lh web/pkg/
elif command -v wasm-pack >/dev/null 2>&1; then
  wasm-pack build crates/organon-wasm --release --target web --out-dir ../../web/pkg
else
  echo "Compiled target/wasm32-unknown-unknown/release/organon_wasm.wasm cleanly."
  echo 'Install wasm-bindgen-cli (`cargo install wasm-bindgen-cli`) or wasm-pack to emit JS glue in web/pkg/.'
fi
