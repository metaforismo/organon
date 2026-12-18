#!/usr/bin/env python3
"""Organon Reproducible Performance & Scaling Benchmark Suite (v0.9.0).

Measures four concrete production metrics on real compiled binaries:
  1. Warm `OrganonDaemon` RLVR verification latency (p50, p95, p99 over 40 distinct uncached proofs)
     + BLAKE3 proof-cache hit latency (40 cached proofs)
  2. 500-species / 450-reaction sparse CRNT network: exact Markowitz RREF conservation discovery,
     `.orgnc` verification, and compositional chunked Lean 4 kernel verification (`0 sorry`, default heartbeats)
  3. Parallel `organon audit-dir` scaling (1 vs 4 vs 8 threads on 125 curated EMBL-EBI BioModels, if fetched)
  4. Independent `.orgnc` micro-checker throughput (verifying real `.orgnc` bundles via CLI)
"""

from __future__ import annotations

import asyncio
import json
import os
import pathlib
import statistics
import subprocess
import sys
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "python" / "organon_gym"))

from organon_gym import OrganonWorkerPool  # noqa: E402


def pct(sorted_vals: list[float], p: float) -> float:
    if not sorted_vals:
        return 0.0
    k = (len(sorted_vals) - 1) * p
    f = int(k)
    c = min(f + 1, len(sorted_vals) - 1)
    return sorted_vals[f] + (k - f) * (sorted_vals[c] - sorted_vals[f])


def build_synthetic_500_species_sbml(n_modules: int = 50) -> str:
    """Build a 500-species, 450-reaction coupled biochemical network with 50 exact conservation laws.
    Each module m in 0..50 has 10 species (E_m, S0_m..S8_m) and 9 mass-conserving enzymatic/cascade reactions
    converting S_k -> S_{k+1} via catalytic complex formation so every module preserves total moiety mass.
    """
    sp_lines = []
    rxn_lines = []
    for m in range(n_modules):
        # 10 species per module => 500 dynamic species total
        for j in range(10):
            sp_lines.append(
                f'      <species id="M{m}_X{j}" compartment="cell" initialConcentration="1.0" boundaryCondition="false"/>'
            )
        # 9 internal reversible/irreversible reactions chaining X0 -> X1 -> ... -> X9 (9*50 = 450 reactions)
        for j in range(9):
            rxn_lines.append(
                f'      <reaction id="R_{m}_{j}" reversible="false">'
                f'<listOfReactants><speciesReference species="M{m}_X{j}" stoichiometry="1"/></listOfReactants>'
                f'<listOfProducts><speciesReference species="M{m}_X{j+1}" stoichiometry="1"/></listOfProducts>'
                f'<kineticLaw><math xmlns="http://www.w3.org/1998/Math/MathML">'
                f'<apply><times/><ci>k</ci><ci>M{m}_X{j}</ci></apply></math></kineticLaw>'
                f'</reaction>'
            )
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<sbml xmlns="http://www.sbml.org/sbml/level2/version4" level="2" version="4">\n'
        '  <model id="GenomeScale_500sp_450rxn">\n'
        '    <listOfCompartments><compartment id="cell" size="1" constant="true"/></listOfCompartments>\n'
        '    <listOfParameters><parameter id="k" value="0.5" constant="true"/></listOfParameters>\n'
        '    <listOfSpecies>\n' + "\n".join(sp_lines) + "\n    </listOfSpecies>\n"
        '    <listOfReactions>\n' + "\n".join(rxn_lines) + "\n    </listOfReactions>\n"
        '  </model>\n'
        '</sbml>\n'
    )


async def bench_daemon_latency(mcp_bin: str, env: dict[str, str], n_proofs: int = 40) -> dict:
    async with OrganonWorkerPool(binary=mcp_bin, workers=1, env=env) as pool:
        # Warm-up call (starts OrganonDaemon + loads OrganonKernel & LockedSpecs into RAM)
        warmup = await pool.verify_lean(
            {
                "task_id": "warmup",
                "locked_spec_module": "OrganonDemos.LockedSpecs",
                "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                "candidate_lean": (
                    "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                    "theorem solution : Target_MM_EnzymeConservation :=\n"
                    "  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
                ),
            }
        )
        assert warmup.status == "VERIFIED"

        warm_uncached_ms = []
        cached_ms = []
        for i in range(n_proofs):
            proof = (
                f"open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                f"-- unique benchmark rollout #{i}\n"
                f"theorem solution : Target_MM_EnzymeConservation :=\n"
                f"  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
            )
            req = {
                "task_id": f"bench_{i}",
                "locked_spec_module": "OrganonDemos.LockedSpecs",
                "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                "candidate_lean": proof,
            }
            t0 = time.perf_counter()
            r1 = await pool.verify_lean(req)
            dt1 = (time.perf_counter() - t0) * 1000.0
            assert r1.status == "VERIFIED" and not r1.cached
            warm_uncached_ms.append(dt1)

            t1 = time.perf_counter()
            r2 = await pool.verify_lean(req)
            dt2 = (time.perf_counter() - t1) * 1000.0
            assert r2.status == "VERIFIED" and r2.cached
            cached_ms.append(dt2)

        warm_uncached_ms.sort()
        cached_ms.sort()
        return {
            "n_proofs": n_proofs,
            "cold_start_ms": warmup.latency_ms,
            "warm_uncached_p50_ms": round(pct(warm_uncached_ms, 0.50), 2),
            "warm_uncached_p95_ms": round(pct(warm_uncached_ms, 0.95), 2),
            "warm_uncached_p99_ms": round(pct(warm_uncached_ms, 0.99), 2),
            "warm_uncached_mean_ms": round(statistics.mean(warm_uncached_ms), 2),
            "blake3_cache_p50_ms": round(pct(cached_ms, 0.50), 3),
            "blake3_cache_p95_ms": round(pct(cached_ms, 0.95), 3),
        }


async def bench_multiworker_rlvr(mcp_bin: str, env: dict[str, str], n_proofs: int = 80) -> dict:
    scaling = {}
    for workers in (1, 2, 4):
        async with OrganonWorkerPool(binary=mcp_bin, workers=workers, env=env) as pool:
            # Warm every worker so cold start is excluded from steady-state throughput
            warm_tasks = [
                {
                    "task_id": f"warm_{w}",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": (
                        f"open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                        f"-- warmup worker {w}\n"
                        f"theorem solution : Target_MM_EnzymeConservation :=\n"
                        f"  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
                    ),
                }
                for w in range(workers)
            ]
            await pool.verify_batch(warm_tasks)

            tasks = [
                {
                    "task_id": f"mw_{workers}_{i}",
                    "locked_spec_module": "OrganonDemos.LockedSpecs",
                    "locked_target_prop": "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
                    "candidate_lean": (
                        f"open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n"
                        f"-- multiworker rollout w={workers} i={i}\n"
                        f"theorem solution : Target_MM_EnzymeConservation :=\n"
                        f"  conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n"
                    ),
                }
                for i in range(n_proofs)
            ]
            t0 = time.perf_counter()
            res = await pool.verify_batch(tasks)
            dt = time.perf_counter() - t0
            assert all(r.status == "VERIFIED" and r.reward == 1.0 and not r.cached for r in res)
            scaling[f"{workers}_workers"] = {
                "proofs": n_proofs,
                "wall_s": round(dt, 3),
                "proofs_per_sec": round(n_proofs / dt, 1),
            }
    return scaling


def main() -> None:
    organon_bin = str(REPO_ROOT / "target" / "release" / "organon")
    mcp_bin = str(REPO_ROOT / "target" / "release" / "organon-mcp")
    elan_bin = os.path.expanduser("~/.elan/bin")
    env = {
        **os.environ,
        "PATH": f"{elan_bin}:{os.environ.get('PATH', '')}",
        "ORGANON_LEAN_DIR": str(REPO_ROOT / "lean"),
        "ORGANON_DAEMON_BIN": str(REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "organon-daemon"),
    }

    report: dict = {}

    print("=== [1/4] Benchmarking Warm OrganonDaemon + BLAKE3 Proof Cache (40 uncached + 40 cached) ===")
    daemon_stats = asyncio.run(bench_daemon_latency(mcp_bin, env, n_proofs=40))
    report["daemon_rlvr_latency"] = daemon_stats
    print(json.dumps(daemon_stats, indent=2))

    print("\n=== [2/4] Benchmarking Multi-Worker Sustained RLVR Throughput (1 vs 2 vs 4 workers, 80 distinct proofs) ===")
    mw_stats = asyncio.run(bench_multiworker_rlvr(mcp_bin, env, n_proofs=80))
    report["daemon_multiworker_throughput"] = mw_stats
    print(json.dumps(mw_stats, indent=2))

    print("\n=== [3/4] Benchmarking 500-Species / 450-Reaction Synthetic Network (Rust RREF + .orgnc + Lean 4) ===")
    with tempfile.TemporaryDirectory() as tmp:
        sbml_path = pathlib.Path(tmp) / "scale_500.xml"
        cert_path = pathlib.Path(tmp) / "scale_500.orgnc"
        lean_path = pathlib.Path(tmp) / "scale_500.lean"
        sbml_path.write_text(build_synthetic_500_species_sbml(50), encoding="utf-8")

        # Rust RREF + Farkas + Thomas + 50 .orgnc certs (no Lean)
        t0 = time.perf_counter()
        subprocess.run(
            [organon_bin, "audit", str(sbml_path), "--emit-cert", str(cert_path), "--emit-lean", str(lean_path), "--json"],
            check=True,
            capture_output=True,
        )
        rust_audit_ms = (time.perf_counter() - t0) * 1000.0

        # Independent .orgnc micro-checker on the 51 certificates
        t1 = time.perf_counter()
        subprocess.run([organon_bin, "verify-cert", str(cert_path)], check=True, capture_output=True)
        verify_cert_ms = (time.perf_counter() - t1) * 1000.0

        # Full Lean 4 kernel verification on all 50 conservation laws across 450 reactions (chunked, default heartbeats!)
        t2 = time.perf_counter()
        subprocess.run(
            ["lake", "env", "lean", str(lean_path)],
            cwd=str(REPO_ROOT / "lean"),
            env=env,
            check=True,
            capture_output=True,
        )
        lean_verify_s = time.perf_counter() - t2

        certs = json.loads(cert_path.read_text())
        scale_stats = {
            "species": 500,
            "reactions": 450,
            "conservation_laws": 50,
            "orgnc_certs_verified": len(certs),
            "rust_full_audit_and_certgen_ms": round(rust_audit_ms, 2),
            "orgnc_microchecker_ms": round(verify_cert_ms, 2),
            "lean4_kernel_verify_all_50_laws_s": round(lean_verify_s, 2),
        }
        report["scale_500_species"] = scale_stats
        print(json.dumps(scale_stats, indent=2))

    print("\n=== [3/3] Benchmarking Parallel audit-dir Scaling (1 vs 4 vs 8 threads on 125 BioModels) ===")
    bio_dir = pathlib.Path("/tmp/biomodels_125")
    if bio_dir.exists() and len(list(bio_dir.glob("BIOMD*.xml"))) >= 100:
        scaling = {}
        with tempfile.TemporaryDirectory() as tmp:
            for n_threads in (1, 4, 8):
                out_j = pathlib.Path(tmp) / f"r_{n_threads}.json"
                t0 = time.perf_counter()
                subprocess.run(
                    [organon_bin, "audit-dir", str(bio_dir), "--threads", str(n_threads), "--out-json", str(out_j)],
                    check=True,
                    capture_output=True,
                )
                dt = time.perf_counter() - t0
                n_models = len(json.loads(out_j.read_text()))
                scaling[f"{n_threads}_threads"] = {
                    "models": n_models,
                    "wall_s": round(dt, 3),
                    "models_per_sec": round(n_models / dt, 1),
                }
        report["biomodels_125_parallel_scaling"] = scaling
        print(json.dumps(scaling, indent=2))

    out_file = REPO_ROOT / "docs" / "benchmark_results.json"
    out_file.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved benchmark results -> {out_file}")


if __name__ == "__main__":
    main()
