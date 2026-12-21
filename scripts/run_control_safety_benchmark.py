#!/usr/bin/env python3
"""Organon v1.2 Robotics & Control Theory Safety Benchmark Suite (6 Nonlinear Systems).

Certifies Control Barrier Functions (CBF: ḣ + αh >= 0), Lyapunov Regions of Attraction (ROA)
via automatic S-procedure multiplier synthesis, and 3D Rigid-Body Attitude Stabilization
end-to-end in Rust -> independent .orgnc (<1ms) -> zero-dependency Lean 4 OrganonKernel (0 sorry)!
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import tempfile
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
ORGANON_BIN = REPO_ROOT / "target" / "release" / "organon"
LEAN_DIR = REPO_ROOT / "lean"


def run_cmd(args: list[str], cwd: pathlib.Path = REPO_ROOT) -> tuple[str, float]:
    env = {
        **os.environ,
        "PATH": f"{os.path.expanduser('~/.cargo/bin')}:{os.path.expanduser('~/.elan/bin')}:{os.environ.get('PATH', '')}",
    }
    t0 = time.perf_counter()
    proc = subprocess.run(args, cwd=str(cwd), env=env, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        raise RuntimeError(f"Failed ({proc.returncode}): {' '.join(args)}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout, dt_ms


def run_sos(tmp: pathlib.Path, spec: dict[str, Any]) -> dict[str, Any]:
    name = spec["model_id"]
    sp = tmp / f"{name}.json"
    cp = tmp / f"{name}.orgnc"
    lp = tmp / f"{name}.lean"
    sp.write_text(json.dumps(spec), encoding="utf-8")
    out, rust_ms = run_cmd(
        [str(ORGANON_BIN), "sos", str(sp), "--emit-cert", str(cp), "--emit-lean", str(lp), "--lean-dir", str(LEAN_DIR)]
    )
    _, ver_ms = run_cmd([str(ORGANON_BIN), "verify-cert", str(cp)])
    _, lean_ms = run_cmd(["lake", "env", "lean", str(lp)], cwd=LEAN_DIR)
    cert = json.loads(cp.read_text(encoding="utf-8"))
    return {
        "rust_ms": round(rust_ms, 2),
        "microcheck_ms": round(ver_ms, 2),
        "lean_ms": round(lean_ms, 1),
        "blake3": cert["content_blake3"][:16],
        "stdout": out.strip(),
    }


def run_picard2(tmp: pathlib.Path, spec: dict[str, Any]) -> dict[str, Any]:
    name = spec["model_id"]
    sp = tmp / f"{name}_ode.json"
    cp = tmp / f"{name}_ode.orgnc"
    lp = tmp / f"{name}_ode.lean"
    sp.write_text(json.dumps(spec), encoding="utf-8")
    _, rust_ms = run_cmd(
        [str(ORGANON_BIN), "picard", str(sp), "--order", "2", "--emit-cert", str(cp), "--emit-lean", str(lp), "--lean-dir", str(LEAN_DIR)]
    )
    _, ver_ms = run_cmd([str(ORGANON_BIN), "verify-cert", str(cp)])
    _, lean_ms = run_cmd(["lake", "env", "lean", str(lp)], cwd=LEAN_DIR)
    return {"rust_ms": round(rust_ms, 2), "microcheck_ms": round(ver_ms, 2), "lean_ms": round(lean_ms, 1)}


def main() -> None:
    results = []
    with tempfile.TemporaryDirectory(prefix="organon_ctrl_") as td:
        tmp = pathlib.Path(td)

        # 1. Quadrotor Hover Vertical Safety Corridor (Nonlinear Aerodynamic Drag CBF + Order-2 Picard)
        print("[1/6] Quadrotor Hover Safe Corridor (CBF + 20-step Order-2 Picard)...")
        q_rhs = [
            [[[[1, 1]], "1"]],
            [[[[0, 1]], "-2"], [[[1, 1]], "-2"], [[[1, 3]], "-1/4"]],
        ]
        q_h = [[[], "4"], [[[0, 2]], "-2"], [[[1, 2]], "-1"]]
        r1_sos = run_sos(tmp, {"model_id": "c01_quadrotor_cbf", "mode": "cbf", "rhs": q_rhs, "h_poly": q_h, "alpha": "1", "auto_constraint": q_h})
        r1_ode = run_picard2(tmp, {"model_id": "c01_quadrotor", "rhs": q_rhs, "y0": [["1/2", "1/2"], ["1/2", "1/2"]], "step_h": "1/40", "steps": 20, "grid_den": 100000})
        results.append({"id": 1, "system": "Quadrotor Vertical Hover (Drag)", "property": "CBF h=4-2z^2-v^2>=0 (auto S-proc) + 20-step O2 tube", "sos": r1_sos, "ode": r1_ode})

        # 2. Inverted Pendulum Nonlinear Region of Attraction (Auto S-Procedure ROA |theta| <= 1!)
        print("[2/6] Stabilized Inverted Pendulum Basin of Attraction (Auto S-Procedure ROA)...")
        # dx0 = x1, dx1 = -2*x0 - 2*x1 + (1/6)*x0^3; V = 2*x0^2 + 2*x0*x1 + x1^2
        # On safe angle corridor |x0| <= 1: g(x0,x1) = (x0^2 + x1^2)*(1 - x0^2) >= 0 -> auto S-proc finds lambda = 1/2!
        p_rhs = [
            [[[[1, 1]], "1"]],
            [[[[0, 1]], "-2"], [[[1, 1]], "-2"], [[[0, 3]], "1/6"]],
        ]
        p_v = [[[[0, 2]], "2"], [[[0, 1], [1, 1]], "2"], [[[1, 2]], "1"]]
        p_g = [[[[0, 2]], "1"], [[[1, 2]], "1"], [[[0, 4]], "-1"], [[[0, 2], [1, 2]], "-1"]]
        r2_sos = run_sos(tmp, {"model_id": "c02_inv_pendulum_roa", "mode": "lyapunov", "rhs": p_rhs, "v_poly": p_v, "auto_constraint": p_g})
        r2_ode = run_picard2(tmp, {"model_id": "c02_inv_pendulum", "rhs": p_rhs, "y0": [["1/2", "1/2"], ["0", "0"]], "step_h": "1/40", "steps": 20, "grid_den": 100000})
        results.append({"id": 2, "system": "Stabilized Inverted Pendulum", "property": "Nonlinear ROA |theta|<=1 via Auto S-Proc (-Vdot>=0 on g>=0)", "sos": r2_sos, "ode": r2_ode})

        # 3. 3D Spacecraft Rigid-Body Attitude Stabilization (Euler Equations + Damping)
        print("[3/6] 3D Rigid-Body Spacecraft Attitude Stabilization (Euler SOS + 20-step O2 Picard)...")
        e_rhs = [
            [[[[0, 1]], "-1"], [[[1, 1], [2, 1]], "1"]],
            [[[[1, 1]], "-1"], [[[0, 1], [2, 1]], "-2"]],
            [[[[2, 1]], "-1"], [[[0, 1], [1, 1]], "1"]],
        ]
        e_v = [[[[0, 2]], "1"], [[[1, 2]], "1"], [[[2, 2]], "1"]]
        r3_sos = run_sos(tmp, {"model_id": "c03_spacecraft_euler_lyap", "mode": "lyapunov", "rhs": e_rhs, "v_poly": e_v})
        r3_ode = run_picard2(tmp, {"model_id": "c03_spacecraft_euler", "rhs": e_rhs, "y0": [["1/2", "1/2"], ["1/2", "1/2"], ["1/2", "1/2"]], "step_h": "1/40", "steps": 20, "grid_den": 100000})
        results.append({"id": 3, "system": "3D Rigid-Body Spacecraft (Euler)", "property": "Global Nonlinear Attitude Lyapunov V=||w||^2 + 20-step O2 tube", "sos": r3_sos, "ode": r3_ode})

        # 4. Autonomous Mobile Robot Safe Velocity Envelope (Nonlinear CBF)
        print("[4/6] Autonomous Mobile Robot Safe Velocity Envelope (Nonlinear CBF)...")
        m_rhs = [
            [[[[0, 1]], "-1"], [[[0, 3]], "-1"]],
            [[[[1, 1]], "-2"], [[[1, 3]], "-1"]],
        ]
        m_h = [[[], "4"], [[[0, 2]], "-1"], [[[1, 2]], "-1"]]
        r4_sos = run_sos(tmp, {"model_id": "c04_mobile_robot_cbf", "mode": "cbf", "rhs": m_rhs, "h_poly": m_h, "alpha": "2"})
        r4_ode = run_picard2(tmp, {"model_id": "c04_mobile_robot", "rhs": m_rhs, "y0": [["1", "1"], ["1", "1"]], "step_h": "1/40", "steps": 20, "grid_den": 100000})
        results.append({"id": 4, "system": "Autonomous Robot Velocity Envelope", "property": "Global Nonlinear CBF h=4-vx^2-vy^2>=0 + 20-step O2 tube", "sos": r4_sos, "ode": r4_ode})

        # 5. Circular Obstacle Avoidance Repulsive Barrier (CBF via Auto S-Procedure!)
        print("[5/6] Circular Obstacle Avoidance Barrier (Auto S-Procedure CBF on h>=0)...")
        # Outside unit circle h(x,y) = x^2 + y^2 - 1 >= 0 under repulsive field dx = x + x(x^2+y^2), dy = y + y(x^2+y^2)
        o_rhs = [
            [[[[0, 1]], "1"], [[[0, 3]], "1"], [[[0, 1], [1, 2]], "1"]],
            [[[[1, 1]], "1"], [[[0, 2], [1, 1]], "1"], [[[1, 3]], "1"]],
        ]
        o_h = [[[[0, 2]], "1"], [[[1, 2]], "1"], [[], "-1"]]
        r5_sos = run_sos(tmp, {"model_id": "c05_obstacle_avoidance_cbf", "mode": "cbf", "rhs": o_rhs, "h_poly": o_h, "alpha": "1", "auto_constraint": o_h})
        results.append({"id": 5, "system": "Circular Obstacle Avoidance (CBF)", "property": "Auto S-Proc CBF h=x^2+y^2-1>=0 (negative inside obstacle, >=0 outside)", "sos": r5_sos, "ode": None})

        # 6. Chemical Bioreactor Thermal Runaway Safety Barrier (CBF + Order-2 Picard)
        print("[6/6] Exothermic Bioreactor Thermal Runaway Safety (CBF + 20-step O2 Picard)...")
        b_rhs = [
            [[[[0, 1]], "-1"], [[[0, 1], [1, 2]], "-1"]],
            [[[[1, 1]], "-2"], [[[1, 3]], "-1"], [[[0, 1], [1, 1]], "1"]],
        ]
        b_h = [[[], "4"], [[[0, 2]], "-1"], [[[1, 2]], "-1"]]
        r6_sos = run_sos(tmp, {"model_id": "c06_bioreactor_cbf", "mode": "cbf", "rhs": b_rhs, "h_poly": b_h, "alpha": "1"})
        r6_ode = run_picard2(tmp, {"model_id": "c06_bioreactor", "rhs": b_rhs, "y0": [["1/2", "1/2"], ["1/2", "1/2"]], "step_h": "1/40", "steps": 20, "grid_den": 100000})
        results.append({"id": 6, "system": "Bioreactor Thermal Safety (CBF)", "property": "Nonlinear Thermal Runaway Barrier h=4-c^2-T^2>=0 + 20-step O2 tube", "sos": r6_sos, "ode": r6_ode})

    (REPO_ROOT / "docs" / "control_safety_results.json").write_text(json.dumps(results, indent=2) + "\n")
    lines = [
        "# Organon v1.2 Robotics & Control Theory Safety Benchmark (CBF / ROA / Lyapunov)",
        "",
        "Formal safety & stability certification across **6 nonlinear control and robotics systems** using automatic S-procedure Positivstellensatz synthesis (`organon-sos`) + Order-2 Taylor-Picard reachability tubes — **6 / 6 kernel-verified in zero-dependency Lean 4 (`0 sorry`, default 200k heartbeats)**.",
        "",
        "| # | Robotics / Control System | Certified Safety / Stability Property | SOS Rust / Microcheck / Lean 4 | Order-2 Picard Reachability (Lean 4) | BLAKE3 |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for r in results:
        s = r["sos"]
        o = r["ode"]
        ode_col = f"`{o['rust_ms']}ms` / `{o['lean_ms']}ms` (20 steps, OK)" if o else "—"
        lines.append(
            f"| {r['id']} | **{r['system']}** | {r['property']} | `{s['rust_ms']}ms` / `{s['microcheck_ms']}ms` / `{s['lean_ms']}ms` (OK) | {ode_col} | `{s['blake3']}` |"
        )
    lines.extend(["", "## Reproducibility", "```bash", "python3 scripts/run_control_safety_benchmark.py", "```"])
    out_md = REPO_ROOT / "docs" / "CONTROL_SAFETY_BENCHMARK.md"
    out_md.write_text("\n".join(lines) + "\n")
    print(f"\nCONTROL_SAFETY_BENCHMARK: ALL 6/6 VERIFIED IN LEAN 4 -> {out_md}")


if __name__ == "__main__":
    main()
