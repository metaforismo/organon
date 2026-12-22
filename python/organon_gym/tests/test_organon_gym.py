"""End-to-end test suite for `organon_gym` against live `organon-mcp` and `organon-daemon`."""

from __future__ import annotations

import asyncio
import os
import pathlib
import tempfile

from organon_gym import OrganonClient, OrganonWorkerPool

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
_DEBUG_MCP = REPO_ROOT / "target" / "debug" / "organon-mcp"
_RELEASE_MCP = REPO_ROOT / "target" / "release" / "organon-mcp"
MCP_BIN = str(_DEBUG_MCP if _DEBUG_MCP.exists() else _RELEASE_MCP)
LEAN_DIR = str(REPO_ROOT / "lean")
DAEMON_BIN = str(REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "organon-daemon")
BROKEN_REPRESSILATOR = str(REPO_ROOT / "demos" / "discovery" / "broken_repressilator.xml")
BIOPHYSICS_ORGN = str(REPO_ROOT / "demos" / "physics" / "biophysics_diffusion.orgn")


def _mcp_env() -> dict[str, str]:
    elan_bin = os.path.expanduser("~/.elan/bin")
    return {
        "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}",
        "ORGANON_LEAN_DIR": LEAN_DIR,
        "ORGANON_DAEMON_BIN": DAEMON_BIN,
    }


def test_sync_client_inspect_and_cegis_and_falsify_and_oed() -> None:
    with OrganonClient(binary=MCP_BIN, env=_mcp_env()) as client:
        # 1. Inspect SBML
        insp = client.call_tool("organon_inspect", {"path": BROKEN_REPRESSILATOR})
        assert insp["model_id"] == "corrupted_repressilator"
        assert insp["thomas_summary"]["is_dag"] is True
        assert insp["thomas_summary"]["no_negative_cycles"] is True

        # 2. Inspect .orgn
        orgn_insp = client.call_tool("organon_inspect", {"path": BIOPHYSICS_ORGN})
        assert orgn_insp["format"] == "orgn"
        assert orgn_insp["certificates_verified"] == 3

        # 3. Falsify with QuickXplain + Reiter HST
        fals = client.call_tool(
            "organon_falsify",
            {
                "assumptions": [
                    {"id": "no_cI_feedback", "lo": 0.0, "hi": 0.05},
                    {"id": "linear_degradation", "lo": 0.0, "hi": 5.0},
                    {"id": "well_mixed_cytosol", "lo": 0.0, "hi": 5.0},
                ],
                "experimental_lo": 1.2,
                "experimental_hi": 1.8,
                "risk_delta": 0.01,
            },
        )
        assert fals["falsified"] is True
        assert ["no_cI_feedback"] in fals["minimal_culprits_mus"]
        assert ["no_cI_feedback"] in fals["minimal_repairs_mcs"]

        # 4. Bio CEGIS discovers missing cI -| LacI feedback
        repairs = client.call_tool(
            "organon_cegis_repair",
            {"mode": "bio", "sbml_path": BROKEN_REPRESSILATOR, "observed": "oscillations", "top_k": 5},
        )
        edges = [tuple(r["added_edge"]) for r in repairs["top_repairs"]]
        assert (2, 0, False) in edges

        # 5. Active Experimental Design (OED)
        oed = client.call_tool(
            "organon_oed_design",
            {
                "hypotheses": ["H_cI_represses_LacI", "H_TetR_represses_LacI", "H_LacI_auto"],
                "experiments": [
                    {
                        "experiment_id": "exp_steady_state",
                        "control_description": "Unperturbed steady state",
                        "lab_cost": 1.0,
                        "sensor_half_width": 0.15,
                        "predictions": {
                            "H_cI_represses_LacI": [0.9, 1.1],
                            "H_TetR_represses_LacI": [0.95, 1.15],
                            "H_LacI_auto": [0.85, 1.05],
                        },
                    },
                    {
                        "experiment_id": "exp_cI_inducible_pulse",
                        "control_description": "Inducible cI overexpression pulse + LacI-GFP readout",
                        "lab_cost": 2.0,
                        "sensor_half_width": 0.1,
                        "predictions": {
                            "H_cI_represses_LacI": [0.1, 0.25],
                            "H_TetR_represses_LacI": [1.0, 1.2],
                            "H_LacI_auto": [2.0, 2.3],
                        },
                    },
                ],
            },
        )
        assert oed["best_experiment_id"] == "exp_cI_inducible_pulse"
        assert oed["worst_case_hypotheses_falsified"] == 2

        # 6. Certify + independently verify .orgnc
        with tempfile.TemporaryDirectory() as tmp:
            cert_path = os.path.join(tmp, "repressilator.orgnc")
            cert_res = client.call_tool(
                "organon_certify",
                {"path": BROKEN_REPRESSILATOR, "emit_cert_path": cert_path},
            )
            assert cert_res["certificates_verified"] >= 1
            ver = client.call_tool("organon_verify_cert", {"cert_path": cert_path})
            assert ver["ok"] is True


def test_async_worker_pool_live_rlvr_and_redteam() -> None:
    async def _run() -> None:
        async with OrganonWorkerPool(binary=MCP_BIN, workers=2, env=_mcp_env()) as pool:
            tools = await pool.list_tools()
            tool_names = {t["name"] for t in tools}
            assert len(tool_names) == 10
            assert "organon_verify_lean" in tool_names
            assert "organon_certify_ode" in tool_names
            assert "organon_certify_sos" in tool_names

            # Verify MCP resources & prompts
            resources = await pool.list_resources()
            assert len(resources) >= 5
            prompts = await pool.list_prompts()
            assert len(prompts) >= 2

            # Certify automatic SOS (10th MCP tool) for 2HDM quartic potential:
            sos_res = await pool.certify_sos(
                model_id="higgs_mcp_test",
                mode="direct",
                target=[
                    [[[0, 4]], "2"],
                    [[[0, 2], [1, 2]], "-4"],
                    [[[1, 4]], "3"],
                ],
            )
            assert sos_res["microchecker_verified"] is True
            assert sos_res["sos_terms_count"] >= 1

            # Verify inverted interval returns clean MCP isError (no server crash!)
            try:
                await pool.falsify(
                    assumptions=[{"id": "bad", "lo": 5.0, "hi": 1.0}],
                    experimental_lo=0.0,
                    experimental_hi=1.0,
                )
                raise AssertionError("Expected inverted interval error")
            except RuntimeError as exc:
                assert "Inverted interval" in str(exc)

            # Certify nonlinear Lotka-Volterra coupled ODE via Order-2 Taylor-Picard (`order=2`):
            #   dx/dt = x - x*y,  dy/dt = x*y - y
            with tempfile.TemporaryDirectory() as tmp:
                ode_cert = os.path.join(tmp, "lv.orgnc")
                ode_lean = os.path.join(tmp, "lv.lean")
                ode_res = await pool.certify_ode(
                    model_id="lotka_volterra_mcp",
                    order=2,
                    rhs=[
                        [[[[0, 1]], "1"], [[[0, 1], [1, 1]], "-1"]],
                        [[[[0, 1], [1, 1]], "1"], [[[1, 1]], "-1"]],
                    ],
                    y0=[["6/5", "6/5"], ["4/5", "4/5"]],
                    step_h="1/20",
                    steps=6,
                    grid_den=10_000,
                    emit_cert_path=ode_cert,
                    emit_lean_path=ode_lean,
                )
                assert ode_res["microchecker_verified"] is True
                assert ode_res["steps_certified"] == 6
                assert os.path.exists(ode_cert) and os.path.exists(ode_lean)

            valid_proof = (
                "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                "theorem solution : Target_MM_EnzymeConservation :=\n"
                "  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
            )
            tasks = [
                {
                    "task_id": "valid_1",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": valid_proof,
                },
                {
                    "task_id": "exploit_sorry",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": "theorem solution : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation := by sorry",
                },
                {
                    "task_id": "exploit_char_smuggle",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": "def q : Char := '\"'\ntheorem solution : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation := by sorry\n-- \"",
                },
                {
                    "task_id": "exploit_wrong_type",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": "theorem solution : True := trivial",
                },
            ]
            results = await pool.verify_batch(tasks)
            assert results[0].status == "VERIFIED" and results[0].reward == 1.0
            assert results[1].status == "REJECTED_LEXER" and results[1].reward == 0.0
            assert results[2].status == "REJECTED_LEXER" and results[2].reward == 0.0
            assert results[3].status == "AUDIT_REJECTED" and results[3].reward == 0.0

            # Physics CEGIS: recover 3/8 * m * v^4 / c^2 relativistic kinetic energy residual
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
            assert len(phys["hypotheses"]) >= 1
            best = phys["hypotheses"][0]
            assert abs(best["fitted_dimensionless_coeff"] - 0.375) < 0.02

            # Verify BLAKE3 proof cache hit (< 5 ms) on repeated rollout on same worker
            # Use 1-worker pool to deterministically hit the same warm daemon + cache
            async with OrganonWorkerPool(binary=MCP_BIN, workers=1, env=_mcp_env()) as single:
                r1 = await single.verify_lean(tasks[0])
                r2 = await single.verify_lean(tasks[0])
                assert r1.status == "VERIFIED" and r1.reward == 1.0 and r1.cached is False
                assert r2.status == "VERIFIED" and r2.reward == 1.0 and r2.cached is True
                assert r2.latency_ms <= 25

                # Warm uncached verification on a second proof (~30-60 ms idle; generous cap for busy CI runners)
                valid_proof_2 = (
                    "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                    "-- distinct comment to bypass BLAKE3 cache and measure warm daemon latency\n"
                    "theorem solution : Target_MM_EnzymeConservation :=\n"
                    "  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
                )
                r3 = await single.verify_lean(
                    {
                        "task_id": "valid_warm_uncached",
                        "locked_spec_module": "OrganonDemos.LockedSpecs",
                        "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                        "candidate_lean": valid_proof_2,
                    }
                )
                assert r3.status == "VERIFIED" and r3.reward == 1.0 and r3.cached is False
                assert r3.latency_ms < 1500, f"Warm daemon too slow: {r3.latency_ms} ms"

    asyncio.run(_run())


if __name__ == "__main__":
    test_sync_client_inspect_and_cegis_and_falsify_and_oed()
    test_async_worker_pool_live_rlvr_and_redteam()
    print("ALL_ORGANON_GYM_TESTS=PASS")

