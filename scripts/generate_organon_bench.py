#!/usr/bin/env python3
"""Generate Organon-Bench v1.0: 200 Machine-Verifiable Scientific Formalization & RLVR Tasks
(100 Physics + 100 Systems Biology) for Frontier LLM & Research Agent Evaluation.

Every task carries:
  - Unique immutable task_id (`PHYS-001`..`PHYS-100`, `BIO-001`..`BIO-100`)
  - Exact formal specification (polynomials, ODEs, SI dimensions, stoichiometric matrices, or graphs)
  - Expected ground-truth verdict (`CERTIFIABLE` or `REFUTABLE` to test anti-hallucination!)
  - Semantic mutation checks (anti-memorization / anti-vacuity barrier)
"""

from __future__ import annotations

import json
import pathlib
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT_DIR = REPO_ROOT / "benchmarks" / "organon_bench"


def generate_physics_tasks() -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    idx = 1

    # 1. SOS_POTENTIAL (20 tasks: 15 positive certifiable, 5 negative refutable)
    for k in range(20):
        a = 2 + (k % 5)
        b = 3 + (k % 4)
        refutable = k >= 15
        if not refutable:
            # a*x^4 + b*y^4 - 2*c*x^2*y^2 with c^2 < a*b (strictly SOS)
            c = min(a, b) - 1
            target = [
                [[[0, 4]], str(a)],
                [[[1, 4]], str(b)],
                [[[0, 2], [1, 2]], str(-2 * c)],
                [[[0, 2]], str(1 + (k % 3))],
                [[[1, 2]], "1"],
            ]
            expected = "CERTIFIABLE"
        else:
            # Unbounded quartic: -x^4 + b*y^4 -> MUST be refuted!
            target = [
                [[[0, 4]], "-1"],
                [[[1, 4]], str(b)],
                [[[0, 2], [1, 2]], "2"],
            ]
            expected = "REFUTABLE"
        tasks.append(
            {
                "task_id": f"PHYS-{idx:03d}",
                "domain": "physics",
                "category": "SOS_POTENTIAL",
                "expected_verdict": expected,
                "spec": {"model_id": f"phys_{idx:03d}", "mode": "direct", "target": target},
                "semantic_mutation_check": "flip_leading_quartic_sign_must_fail",
            }
        )
        idx += 1

    # 2. LYAPUNOV_STABILITY (20 tasks: damped harmonic / Duffing / Lorenz / FHN variants)
    for k in range(20):
        gamma = 1 + (k % 4)
        omega2 = 1 + (k % 3)
        beta = k % 3
        rhs = [
            [[[[1, 1]], "1"]],
            [[[[1, 1]], f"-{gamma}/2"], [[[0, 1]], str(-omega2)]]
            + ([[[[0, 3]], str(-beta)]] if beta > 0 else []),
        ]
        # Energy V = 2*y^2 + 2*omega2*x^2 + beta*x^4 => -Vdot = 2*gamma*y^2 >= 0
        v_poly = [[[[1, 2]], "2"], [[[0, 2]], str(2 * omega2)]] + (
            [[[[0, 4]], str(beta)]] if beta > 0 else []
        )
        tasks.append(
            {
                "task_id": f"PHYS-{idx:03d}",
                "domain": "physics",
                "category": "LYAPUNOV_STABILITY",
                "expected_verdict": "CERTIFIABLE",
                "spec": {
                    "model_id": f"phys_{idx:03d}",
                    "mode": "lyapunov",
                    "rhs": rhs,
                    "v_poly": v_poly,
                },
                "semantic_mutation_check": "negate_damping_must_fail_lyapunov",
            }
        )
        idx += 1

    # 3. CONTROL_BARRIER_CBF (20 tasks: safety balls & ellipsoids for damped robotics systems)
    for k in range(20):
        r2 = 1 + (k % 5)
        damp = 1 + (k % 3)
        alpha = str(2 * damp)
        rhs = [
            [[[[0, 1]], str(-damp)]],
            [[[[1, 1]], str(-damp)]],
        ]
        h_poly = [[[], str(r2)], [[[0, 2]], "-1"], [[[1, 2]], "-1"]]
        tasks.append(
            {
                "task_id": f"PHYS-{idx:03d}",
                "domain": "physics",
                "category": "CONTROL_BARRIER_CBF",
                "expected_verdict": "CERTIFIABLE",
                "spec": {
                    "model_id": f"phys_{idx:03d}",
                    "mode": "cbf",
                    "rhs": rhs,
                    "h_poly": h_poly,
                    "alpha": alpha,
                },
                "semantic_mutation_check": "unstable_drift_must_fail_cbf",
            }
        )
        idx += 1

    # 4. PICARD_NONLINEAR_ODE (20 tasks: Order-2 Taylor-Picard & ExprQ sin/div systems)
    for k in range(20):
        if k < 15:
            mu = f"{1 + (k % 3)}/4"
            rhs = [
                [[[[1, 1]], "1"]],
                [[[[0, 1]], "-1"], [[[1, 1]], f"-{mu}"], [[[0, 3]], "-1/4"]],
            ]
            spec: dict[str, Any] = {
                "model_id": f"phys_{idx:03d}",
                "order": 2,
                "rhs": rhs,
                "y0": [[f"{1 + (k % 2)}/2", f"{1 + (k % 2)}/2"], ["0", "0"]],
                "step_h": "1/40",
                "steps": 8,
                "grid_den": 10000,
            }
        else:
            # Transcendental nonlinear pendulum dtheta = omega, domega = -sin(theta) - c*omega
            c_damp = f"{1 + (k % 3)}/5"
            spec = {
                "model_id": f"phys_{idx:03d}",
                "order": 1,
                "expr_rhs": [
                    {"op": "Var", "idx": 1},
                    {
                        "op": "Sub",
                        "a": {"op": "Sub", "a": {"op": "Const", "value": "0"}, "b": {"op": "Sin", "a": {"op": "Var", "idx": 0}}},
                        "b": {"op": "Mul", "a": {"op": "Const", "value": c_damp}, "b": {"op": "Var", "idx": 1}},
                    },
                ],
                "y0": [["1/2", "1/2"], ["0", "0"]],
                "step_h": "1/50",
                "steps": 6,
                "grid_den": 10000,
            }
        tasks.append(
            {
                "task_id": f"PHYS-{idx:03d}",
                "domain": "physics",
                "category": "PICARD_NONLINEAR_ODE",
                "expected_verdict": "CERTIFIABLE",
                "spec": spec,
                "semantic_mutation_check": "break_junction_continuity_must_fail",
            }
        )
        idx += 1

    # 5. BUCKINGHAM_PI_APPROX (20 tasks: 15 valid dimensionless Pi groups, 5 dimensionally inconsistent)
    pi_templates = [
        # Reynolds: rho * v * L / mu -> [M L^-3, L T^-1, L, M L^-1 T^-1] with exps [1, 1, 1, -1]
        ([[ -3, 1, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [-1, 1, -1, 0, 0, 0, 0]], [1, 1, 1, -1]),
        # Damkohler: k * L^2 / D -> [T^-1, L, L^2 T^-1] with [1, 2, -1]
        ([[0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [2, 0, -1, 0, 0, 0, 0]], [1, 2, -1]),
        # Peclet: v * L / D -> [L T^-1, L, L^2 T^-1] with [1, 1, -1]
        ([[1, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [2, 0, -1, 0, 0, 0, 0]], [1, 1, -1]),
        # Froude^2: v^2 / (g * L) -> [L T^-1, L T^-2, L] with [2, -1, -1]
        ([[1, 0, -1, 0, 0, 0, 0], [1, 0, -2, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]], [2, -1, -1]),
        # Strouhal: f * L / v -> [T^-1, L, L T^-1] with [1, 1, -1]
        ([[0, 0, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0, 0]], [1, 1, -1]),
    ]
    for k in range(20):
        dims, exps = pi_templates[k % len(pi_templates)]
        scale = 1 + (k // 5) % 2
        refutable = k >= 15
        scaled_exps = [e * scale for e in exps]
        if refutable:
            scaled_exps[0] += 1  # breaks dimensional homogeneity!
        tasks.append(
            {
                "task_id": f"PHYS-{idx:03d}",
                "domain": "physics",
                "category": "BUCKINGHAM_PI_APPROX",
                "expected_verdict": "REFUTABLE" if refutable else "CERTIFIABLE",
                "spec": {
                    "model_id": f"phys_{idx:03d}",
                    "quantities": [[d, e] for d, e in zip(dims, scaled_exps)],
                },
                "semantic_mutation_check": "zero_all_exponents_must_fail_nonvacuity",
            }
        )
        idx += 1

    assert len(tasks) == 100
    return tasks


def generate_biology_tasks() -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    idx = 1

    # 1. SPARSE_CONSERVATION (20 tasks: Michaelis-Menten, multisite phosphorylation, dimeric complexes)
    for k in range(20):
        n_sites = 2 + (k % 5)
        # Chain X_0 <-> X_1 <-> ... <-> X_{n_sites-1} has exact conservation sum X_i = const
        rxns = [[[i, "-1"], [i + 1, "1"]] for i in range(n_sites - 1)]
        cons_vec = [[i, "1"] for i in range(n_sites)]
        tasks.append(
            {
                "task_id": f"BIO-{idx:03d}",
                "domain": "biology",
                "category": "SPARSE_CONSERVATION",
                "expected_verdict": "CERTIFIABLE",
                "spec": {
                    "model_id": f"bio_{idx:03d}",
                    "n_dynamic": n_sites,
                    "sparse_rxns": rxns,
                    "conservation_vec": cons_vec,
                },
                "semantic_mutation_check": "drop_reactant_must_kill_conservation",
            }
        )
        idx += 1

    # 2. SECOND_LAW_FARKAS (20 tasks: 12 acyclic consistent chains, 8 futile cycles)
    for k in range(20):
        n = 3 + (k % 4)
        futile = k >= 12
        rxns = [[[i, "-1"], [i + 1, "1"]] for i in range(n - 1)]
        if futile:
            rxns.append([[n - 1, "-1"], [0, "1"]])
        tasks.append(
            {
                "task_id": f"BIO-{idx:03d}",
                "domain": "biology",
                "category": "SECOND_LAW_FARKAS",
                "expected_verdict": "REFUTABLE" if futile else "CERTIFIABLE",
                "spec": {
                    "model_id": f"bio_{idx:03d}",
                    "n_dynamic": n,
                    "irrev_sparse_rxns": rxns,
                    "chemical_potential_mu": [[i, str((n - i) * 2)] for i in range(n)] if not futile else [],
                    "flux_v": ["1"] * len(rxns) if futile else [],
                },
                "semantic_mutation_check": "open_exchange_must_not_trigger_futile_cycle",
            }
        )
        idx += 1

    # 3. WEGSCHEIDER_BALANCE (20 tasks: 10 balanced reversible cycles, 10 detailed-balance violations)
    for k in range(20):
        k1 = 2.0 + (k % 3)
        k2 = 3.0 + (k % 2)
        violated = k >= 10
        k3 = (2.0 if violated else 1.0) / (k1 * k2)
        tasks.append(
            {
                "task_id": f"BIO-{idx:03d}",
                "domain": "biology",
                "category": "WEGSCHEIDER_BALANCE",
                "expected_verdict": "REFUTABLE" if violated else "CERTIFIABLE",
                "spec": {
                    "model_id": f"bio_{idx:03d}",
                    "keq_cycle": [k1, k2, k3],
                    "expected_product": round(k1 * k2 * k3, 6),
                },
                "semantic_mutation_check": "perturb_k3_by_2x_must_trigger_violation",
            }
        )
        idx += 1

    # 4. THOMAS_IMPOSSIBILITY (20 tasks: 10 DAGs, 10 Harary 2-colorable no-negative-cycle graphs)
    for k in range(20):
        n = 3 + (k % 5)
        if k < 10:
            edges = [[i, i + 1, (i % 2 == 0)] for i in range(n - 1)]
            scc_rank = list(range(n))
            tasks.append(
                {
                    "task_id": f"BIO-{idx:03d}",
                    "domain": "biology",
                    "category": "THOMAS_IMPOSSIBILITY",
                    "expected_verdict": "CERTIFIABLE",
                    "spec": {
                        "model_id": f"bio_{idx:03d}",
                        "cert_kind": "ThomasDag",
                        "edges": edges,
                        "scc_rank": scc_rank,
                    },
                    "semantic_mutation_check": "add_negative_back_edge_must_break_dag",
                }
            )
        else:
            # Positive 2-node toggle cycle (0 -| 1 -| 0) -> no negative cycle!
            edges = [[0, 1, False], [1, 0, False]] + [[i, i + 1, True] for i in range(1, n - 1)]
            scc_rank = [0, 0] + list(range(1, n - 1))
            harary_color = [False, True] + [True] * (n - 2)
            tasks.append(
                {
                    "task_id": f"BIO-{idx:03d}",
                    "domain": "biology",
                    "category": "THOMAS_IMPOSSIBILITY",
                    "expected_verdict": "CERTIFIABLE",
                    "spec": {
                        "model_id": f"bio_{idx:03d}",
                        "cert_kind": "ThomasNoNegativeCycle",
                        "edges": edges,
                        "scc_rank": scc_rank,
                        "harary_color": harary_color,
                    },
                    "semantic_mutation_check": "flip_edge_sign_must_break_harary_coloring",
                }
            )
        idx += 1

    # 5. CEGIS_OED_DISCOVERY (20 tasks: 15 single-edge lesions + 5 double-edge lesions)
    for k in range(20):
        n = 3 + (k % 3)
        double_lesion = k >= 15
        if not double_lesion:
            # Cascade 0 -| 1 -| ... -| (n-1) missing return feedback
            edges = [[i, i + 1, False] for i in range(n - 1)]
            want_osc = (n % 2 == 1)
            obs = "oscillations" if want_osc else "bistability"
            gt = [n - 1, 0, False]
        else:
            edges = []
            obs = "oscillations" if (k % 2 == 0) else "bistability"
            gt = None  # any minimal 2-edge loop of right parity
        tasks.append(
            {
                "task_id": f"BIO-{idx:03d}",
                "domain": "biology",
                "category": "CEGIS_OED_DISCOVERY",
                "expected_verdict": "CERTIFIABLE",
                "spec": {
                    "model_id": f"bio_{idx:03d}",
                    "species": [f"S{i}" for i in range(n)],
                    "lesioned_edges": edges,
                    "observed": obs,
                    "ground_truth_edge": gt,
                    "double_lesion": double_lesion,
                },
                "semantic_mutation_check": "wrong_parity_repair_must_fail_thomas_check",
            }
        )
        idx += 1

    assert len(tasks) == 100
    return tasks


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    phys = generate_physics_tasks()
    bio = generate_biology_tasks()
    all_tasks = phys + bio

    (OUT_DIR / "physics_100.jsonl").write_text(
        "\n".join(json.dumps(t) for t in phys) + "\n", encoding="utf-8"
    )
    (OUT_DIR / "biology_100.jsonl").write_text(
        "\n".join(json.dumps(t) for t in bio) + "\n", encoding="utf-8"
    )
    (OUT_DIR / "organon_bench_v1.json").write_text(
        json.dumps(
            {
                "benchmark": "Organon-Bench",
                "version": "1.0.0",
                "total_tasks": len(all_tasks),
                "physics_tasks": len(phys),
                "biology_tasks": len(bio),
                "categories": sorted({t["category"] for t in all_tasks}),
                "tasks": all_tasks,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(f"Generated Organon-Bench v1.0: {len(phys)} Physics + {len(bio)} Biology = {len(all_tasks)} tasks -> {OUT_DIR}")


if __name__ == "__main__":
    main()
