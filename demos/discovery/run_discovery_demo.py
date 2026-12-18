#!/usr/bin/env python3
"""Demo 3 — End-to-End Autonomous Scientific Discovery Loop + Live RLVR Red-Team.

Demonstrates how an autonomous research agent using `organon-mcp` & `organon_gym`:
  1. Inspects a corrupted biological oscillator (`broken_repressilator.xml`) in < 250 tokens
  2. Falsifies the model against observed sustained oscillations (QuickXplain + Reiter HST, δ=0.01)
  3. Synthesizes minimal missing mechanisms via CEGIS (discovers `cI -| LacI`)
  4. Designs the optimal next discriminating lab experiment via OED
  5. Certifies & independently cross-verifies `.orgnc` certificates (< 1 ms)
  6. Recovers the first relativistic kinetic-energy correction `3/8 m v^4 / c^2` via Physics CEGIS
  7. Executes a live RLVR batch against warm `organon-daemon` (valid proof = 1.0, exploits = 0.0)
"""

from __future__ import annotations

import asyncio
import json
import os
import pathlib
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "python" / "organon_gym"))

from organon_gym import OrganonWorkerPool  # noqa: E402


async def main() -> None:
    mcp_bin = str(REPO_ROOT / "target" / "debug" / "organon-mcp")
    if not os.path.exists(mcp_bin):
        mcp_bin = str(REPO_ROOT / "target" / "release" / "organon-mcp")
    elan_bin = os.path.expanduser("~/.elan/bin")
    env = {
        "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}",
        "ORGANON_LEAN_DIR": str(REPO_ROOT / "lean"),
        "ORGANON_DAEMON_BIN": str(REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "organon-daemon"),
    }

    sbml = str(REPO_ROOT / "demos" / "discovery" / "broken_repressilator.xml")

    async with OrganonWorkerPool(binary=mcp_bin, workers=2, env=env) as pool:
        print("=== [1/6] Inspecting corrupted repressilator (< 250 tokens) ===")
        insp = await pool.inspect(sbml)
        print(json.dumps(insp, indent=2))

        print("\n=== [2/6] Calibrated Falsification (QuickXplain + Reiter HST, delta=0.01) ===")
        blame = await pool.falsify(
            assumptions=[
                {"id": "missing_cI_to_LacI_feedback", "lo": 0.0, "hi": 0.05},
                {"id": "hill_cooperativity_n2", "lo": 0.0, "hi": 5.0},
                {"id": "well_mixed_cytosol", "lo": 0.0, "hi": 5.0},
            ],
            experimental_lo=1.2,
            experimental_hi=1.8,
            risk_delta=0.01,
        )
        print(json.dumps(blame, indent=2))

        print("\n=== [3/6] Bio CEGIS: Synthesizing Minimal Missing Regulatory Feedback ===")
        repairs = await pool.cegis_bio(sbml, observed="oscillations", top_k=5)
        print(json.dumps(repairs, indent=2))

        print("\n=== [4/6] Active Experimental Design (OED): Next Lab Experiment ===")
        oed = await pool.oed_design(
            hypotheses=["H_cI_inhibits_LacI", "H_TetR_inhibits_LacI", "H_cI_activates_TetR"],
            experiments=[
                {
                    "experiment_id": "exp_steady_state",
                    "control_description": "Baseline fluorescence readout",
                    "lab_cost": 1.0,
                    "sensor_half_width": 0.15,
                    "predictions": {
                        "H_cI_inhibits_LacI": [0.9, 1.1],
                        "H_TetR_inhibits_LacI": [0.95, 1.15],
                        "H_cI_activates_TetR": [0.85, 1.05],
                    },
                },
                {
                    "experiment_id": "exp_cI_pulse_readout_LacI",
                    "control_description": "Inducible cI overexpression pulse + LacI-GFP time course",
                    "lab_cost": 2.0,
                    "sensor_half_width": 0.1,
                    "predictions": {
                        "H_cI_inhibits_LacI": [0.1, 0.25],
                        "H_TetR_inhibits_LacI": [1.0, 1.2],
                        "H_cI_activates_TetR": [2.0, 2.3],
                    },
                },
            ],
        )
        print(json.dumps(oed, indent=2))

        print("\n=== [5/6] Physics CEGIS: Recovering Relativistic Correction (3/8 m v^4 / c^2) ===")
        c = 3.0e8
        ms = [1.0, 2.0, 1.5, 0.8, 3.0, 2.5]
        vs = [1.0e7, 2.0e7, 3.0e7, 4.0e7, 5.0e7, 6.0e7]
        residuals = [
            ((1.0 / (1.0 - (v / c) ** 2) ** 0.5) - 1.0) * m * c * c - 0.5 * m * v * v
            for m, v in zip(ms, vs)
        ]
        phys = await pool.cegis_physics(
            quantities=[
                {"name": "m", "dim": {"l": 0, "m": 1, "t": 0, "i": 0, "theta": 0, "n": 0, "j": 0, "scale_exp10": 0}, "samples": ms},
                {"name": "v", "dim": {"l": 1, "m": 0, "t": -1, "i": 0, "theta": 0, "n": 0, "j": 0, "scale_exp10": 0}, "samples": vs},
                {"name": "c", "dim": {"l": 1, "m": 0, "t": -1, "i": 0, "theta": 0, "n": 0, "j": 0, "scale_exp10": 0}, "samples": [c] * len(ms)},
            ],
            target_dim={"l": 2, "m": 1, "t": -2, "i": 0, "theta": 0, "n": 0, "j": 0, "scale_exp10": 0},
            empirical_residuals=residuals,
            max_total_degree=7,
            top_k=3,
        )
        print(json.dumps(phys, indent=2))

        print("\n=== [6/6] Live RLVR Verification (Warm OrganonDaemon + BLAKE3 Cache) ===")
        with tempfile.TemporaryDirectory() as tmp:
            cert_path = os.path.join(tmp, "repressilator.orgnc")
            cert = await pool.certify(sbml, emit_cert_path=cert_path)
            print("Certified .orgnc:", cert)
        valid_proof = (
            "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
            "theorem solution : Target_MM_EnzymeConservation :=\n"
            "  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
        )
        rlvr = await pool.verify_batch(
            [
                {
                    "task_id": "valid_conservation",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": valid_proof,
                },
                {
                    "task_id": "exploit_native_decide",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in theorem solution : Target_MM_EnzymeConservation := conservation_for_all_kinetics 4 mmRxns enzymeTree (by native_decide)",
                },
            ]
        )
        for r in rlvr:
            print(r)


if __name__ == "__main__":
    asyncio.run(main())
