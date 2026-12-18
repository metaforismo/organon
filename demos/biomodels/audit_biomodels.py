#!/usr/bin/env python3
"""Demo 1 — Reproducible Curated BioModels Audit Runner.

Runs the standalone `organon` binary across every curated SBML file in
`demos/biomodels/models/`, cross-verifies all `.orgnc` certificates,
kernel-verifies a sample of emitted Lean 4 conservation modules via `lake env lean`,
and saves structured results to `demos/biomodels/audit_report.json`.
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
MODELS_DIR = REPO_ROOT / "demos" / "biomodels" / "models"
REPORT_PATH = REPO_ROOT / "demos" / "biomodels" / "audit_report.json"


def find_organon_bin() -> str:
    for profile in ("release", "debug"):
        p = REPO_ROOT / "target" / profile / "organon"
        if p.exists():
            return str(p)
    raise FileNotFoundError("Build `organon` first with `cargo build --bins`")


def main() -> None:
    organon = find_organon_bin()
    t0 = time.perf_counter()
    subprocess.run(
        [organon, "audit-dir", "demos/biomodels/models", "--out-json", str(REPORT_PATH)],
        check=True,
        cwd=REPO_ROOT,
    )
    dt = time.perf_counter() - t0
    rows = json.loads(REPORT_PATH.read_text())

    total = len(rows)
    total_cons = sum(r["conservation_laws"] for r in rows)
    total_certs = sum(r["certificates_verified"] for r in rows)
    pos_models = [r for r in rows if r["positivity_bugs"] > 0]
    futile_models = [r for r in rows if r["second_law_status"].startswith("FUTILE_CYCLE")]
    fn_inlined = sum(r["function_definitions_inlined"] for r in rows)

    classes: dict[str, int] = {}
    for r in rows:
        classes[r["model_class"]] = classes.get(r["model_class"], 0) + 1

    print(f"Audited {total} real curated BioModels SBML files in {dt:.2f}s")
    print(f"  Model classes                : {classes}")
    print(f"  Exact conservation laws      : {total_cons}")
    print(f"  Verified .orgnc certificates : {total_certs}")
    print(f"  <functionDefinition> inlined : {fn_inlined}")
    print(f"  Models w/ positivity flags   : {len(pos_models)}")
    print(f"  Models w/ futile cycles      : {len(futile_models)}")

    # Kernel-verify Lean 4 conservation proofs on up to 5 real BioModels with conservation laws
    elan_bin = os.path.expanduser("~/.elan/bin")
    env = {**os.environ, "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}"}
    lean_verified = 0
    with tempfile.TemporaryDirectory() as tmp:
        for r in rows:
            if r["conservation_laws"] > 0 and lean_verified < 5:
                lean_out = pathlib.Path(tmp) / f"{r['model_id']}.lean"
                cert_out = pathlib.Path(tmp) / f"{r['model_id']}.orgnc"
                subprocess.run(
                    [
                        organon,
                        "audit",
                        r["file"],
                        "--emit-cert",
                        str(cert_out),
                        "--emit-lean",
                        str(lean_out),
                        "--run-lean-check",
                        "--lean-dir",
                        str(REPO_ROOT / "lean"),
                    ],
                    check=True,
                    env=env,
                    stdout=subprocess.DEVNULL,
                )
                lean_verified += 1
                print(f"  [LEAN 4 KERNEL VERIFIED] {r['model_id']} ({r['conservation_laws']} conservation laws)")

    print(f"Lean 4 kernel verified {lean_verified} real BioModels end-to-end with 0 sorry.")


if __name__ == "__main__":
    main()
