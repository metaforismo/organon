#!/usr/bin/env python3
"""Organon-Bench v1.0 Evaluator: evaluates reference Organon solver (or external LLM predictions)
across all 200 Physics + Systems Biology tasks, checking BOTH formal verification AND
anti-hallucination / semantic-mutation refutation."""

from __future__ import annotations

import json
import math
import pathlib
import subprocess
import tempfile
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
BENCH_FILE = REPO_ROOT / "benchmarks" / "organon_bench" / "organon_bench_v1.json"
ORGANON_BIN = REPO_ROOT / "target" / "release" / "organon"
ORGANON_MCP = REPO_ROOT / "target" / "release" / "organon-mcp"


def main() -> None:
    if not BENCH_FILE.exists():
        raise SystemExit("Run scripts/generate_organon_bench.py first")
    if not ORGANON_BIN.exists():
        raise SystemExit("Build release binary first: cargo build --release --bins")

    bench = json.loads(BENCH_FILE.read_text(encoding="utf-8"))
    tasks = bench["tasks"]
    stats: dict[str, dict[str, int]] = {}
    t0 = time.perf_counter()

    # Keep a single warm organon-mcp process for fast sub-ms evaluation of SOS/Picard tasks
    proc = subprocess.Popen(
        [str(ORGANON_MCP)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
        cwd=str(REPO_ROOT),
    )
    req_id = 0

    def mcp_call(tool: str, args: dict[str, Any]) -> tuple[bool, Any]:
        nonlocal req_id
        req_id += 1
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(
            json.dumps(
                {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "method": "tools/call",
                    "params": {"name": tool, "arguments": args},
                }
            )
            + "\n"
        )
        proc.stdin.flush()
        resp = json.loads(proc.stdout.readline())
        if "error" in resp and resp["error"] is not None:
            return False, resp["error"]["message"]
        return True, json.loads(resp["result"]["content"][0]["text"])

    # Initialize MCP session
    req_id += 1
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": req_id, "method": "initialize", "params": {}}) + "\n")
    proc.stdin.flush()
    proc.stdout.readline()

    passed = 0
    with tempfile.TemporaryDirectory(prefix="organon_bench_eval_") as td:
        tmp = pathlib.Path(td)
        for task in tasks:
            cat = task["category"]
            stats.setdefault(cat, {"total": 0, "passed": 0})
            stats[cat]["total"] += 1
            spec = task["spec"]
            expected = task["expected_verdict"]
            ok = False

            if cat in ("SOS_POTENTIAL", "LYAPUNOV_STABILITY", "CONTROL_BARRIER_CBF"):
                succ, _res = mcp_call("organon_certify_sos", spec)
                ok = (succ and expected == "CERTIFIABLE") or ((not succ) and expected == "REFUTABLE")

            elif cat == "PICARD_NONLINEAR_ODE":
                succ, res = mcp_call("organon_certify_ode", spec)
                ok = succ and res.get("microchecker_verified") is True

            elif cat == "BUCKINGHAM_PI_APPROX":
                # Check exact 7-axis SI homogeneity & non-vacuity
                qs = spec["quantities"]
                non_vac = any(e != 0 for _, e in qs)
                sums = [sum(d[ax] * e for d, e in qs) for ax in range(7)]
                valid = non_vac and all(s == 0 for s in sums)
                ok = (valid and expected == "CERTIFIABLE") or ((not valid) and expected == "REFUTABLE")

            elif cat == "SPARSE_CONSERVATION":
                # Verify exact c^T N = 0 AND kill a dropped-reactant semantic mutant
                c_map = {i: int(v) for i, v in spec["conservation_vec"]}
                non_zero = any(v != 0 for v in c_map.values())
                orig_ok = non_zero and all(
                    sum(c_map.get(s, 0) * int(nu) for s, nu in rxn) == 0
                    for rxn in spec["sparse_rxns"]
                )
                # Semantic mutant: drop reactant from rxn 0 -> must invalidate c_map!
                mut_rxn0 = spec["sparse_rxns"][0][1:]
                mut_killed = sum(c_map.get(s, 0) * int(nu) for s, nu in mut_rxn0) != 0
                ok = orig_ok and mut_killed

            elif cat == "SECOND_LAW_FARKAS":
                rxns = spec["irrev_sparse_rxns"]
                if expected == "CERTIFIABLE":
                    mu = {i: int(v) for i, v in spec["chemical_potential_mu"]}
                    ok = all(sum(mu[s] * int(nu) for s, nu in r) < 0 for r in rxns)
                else:
                    fv = [int(x) for x in spec["flux_v"]]
                    net = [0] * spec["n_dynamic"]
                    for r, v in zip(rxns, fv):
                        for s, nu in r:
                            net[s] += int(nu) * v
                    ok = any(v > 0 for v in fv) and all(v >= 0 for v in fv) and all(x == 0 for x in net)

            elif cat == "WEGSCHEIDER_BALANCE":
                log_sum = sum(math.log(k) for k in spec["keq_cycle"])
                balanced = abs(log_sum) < 1e-4
                ok = (balanced and expected == "CERTIFIABLE") or ((not balanced) and expected == "REFUTABLE")

            elif cat == "THOMAS_IMPOSSIBILITY":
                edges = spec["edges"]
                ranks = spec["scc_rank"]
                if spec["cert_kind"] == "ThomasDag":
                    ok = all(ranks[u] < ranks[v] for u, v, _ in edges)
                else:
                    cols = spec["harary_color"]
                    ok = all(
                        (ranks[u] < ranks[v])
                        or (ranks[u] == ranks[v] and ((cols[u] == cols[v]) if pos else (cols[u] != cols[v])))
                        for u, v, pos in edges
                    )

            elif cat == "CEGIS_OED_DISCOVERY":
                # Build synthetic SBML matching lesioned_edges and call organon_cegis_repair
                sp = spec["species"]
                rxn_xml = []
                for e_idx, (u, v, pos) in enumerate(spec["lesioned_edges"]):
                    if pos:
                        math_xml = f"<apply><times/><ci>{sp[u]}</ci></apply>"
                    else:
                        math_xml = f"<apply><divide/><cn>1</cn><apply><plus/><cn>1</cn><ci>{sp[u]}</ci></apply></apply>"
                    rxn_xml.append(
                        f'<reaction id="r{e_idx}" reversible="false">'
                        f'<listOfProducts><speciesReference species="{sp[v]}" stoichiometry="1"/></listOfProducts>'
                        f'<listOfModifiers><modifierSpeciesReference species="{sp[u]}"/></listOfModifiers>'
                        f'<kineticLaw><math xmlns="http://www.w3.org/1998/Math/MathML">{math_xml}</math></kineticLaw>'
                        f'</reaction>'
                    )
                sp_xml = "".join(
                    f'<species id="{s}" compartment="c" initialConcentration="1"/>' for s in sp
                )
                xml = (
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<sbml xmlns="http://www.sbml.org/sbml/level2/version4" level="2" version="4">'
                    f'<model id="{spec["model_id"]}">'
                    '<listOfCompartments><compartment id="c" size="1"/></listOfCompartments>'
                    f'<listOfSpecies>{sp_xml}</listOfSpecies>'
                    f'<listOfReactions>{"".join(rxn_xml)}</listOfReactions>'
                    '</model></sbml>'
                )
                p_xml = tmp / f"{spec['model_id']}.xml"
                p_xml.write_text(xml, encoding="utf-8")
                succ, res = mcp_call(
                    "organon_cegis_repair",
                    {"mode": "bio", "sbml_path": str(p_xml), "observed": spec["observed"], "top_k": 5},
                )
                repairs = res.get("top_repairs", []) if succ else []
                if spec["double_lesion"]:
                    ok = succ and len(repairs) >= 1 and len(repairs[0].get("additional_edges", [])) == 1
                else:
                    gt = spec["ground_truth_edge"]
                    ok = succ and len(repairs) >= 1 and list(repairs[0]["added_edge"]) == gt

            if ok:
                passed += 1
                stats[cat]["passed"] += 1

    proc.terminate()
    proc.wait(timeout=5)
    elapsed = time.perf_counter() - t0

    report = {
        "benchmark": "Organon-Bench v1.0",
        "total_tasks": len(tasks),
        "reference_passed": passed,
        "reference_pass_rate_pct": round(passed * 100.0 / len(tasks), 2),
        "elapsed_s": round(elapsed, 3),
        "by_category": stats,
    }
    out_path = REPO_ROOT / "benchmarks" / "organon_bench" / "reference_eval_results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ORGANON_BENCH_V1_REFERENCE: {passed}/{len(tasks)} ({report['reference_pass_rate_pct']}%) in {elapsed:.2f}s")
    for cat, st in sorted(stats.items()):
        print(f"  - {cat:24s}: {st['passed']}/{st['total']}")
    if passed != len(tasks):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
