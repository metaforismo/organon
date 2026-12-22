#!/usr/bin/env python3
"""Organon Rattle-Style Deliberate Bug-Injection Mutation Audit.

"A contract can be too weak and still prove. Cover each case of the result and
the new state, then break the body on purpose and check that the build refuses it."

Injects 14 plausible, compiling logic bugs ONE AT A TIME across the Lean 4 TCB
and core Rust verification crates, runs the corresponding test/build gate,
restores the exact original bytes unconditionally in `finally`, and reports
kill rate (target: 14/14 = 100.0%).
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import time
from dataclasses import dataclass

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Mutant:
    id: str
    crate: str
    description: str
    rel_path: str
    old_str: str
    new_str: str
    check_cmd: list[str]
    cwd: str = "."


MUTANTS: list[Mutant] = [
    Mutant(
        id="M01",
        crate="organon-ir",
        description="Break exact decimal parsing exponent scaling",
        rel_path="crates/organon-ir/src/lib.rs",
        old_str="        let den = ten.pow(total_exp.unsigned_abs() as u32);",
        new_str="        let den = ten.pow((total_exp.unsigned_abs() as u32).saturating_sub(1));",
        check_cmd=["cargo", "test", "-p", "organon-ir"],
    ),
    Mutant(
        id="M02",
        crate="organon-numerics",
        description="Round Picard interval INWARD instead of OUTWARD (breaks containment soundness)",
        rel_path="crates/organon-numerics/src/lib.rs",
        old_str="let lo_k = floor_rat(&lo_scaled);\n    let hi_k = ceil_rat(&hi_scaled);",
        new_str="let lo_k = ceil_rat(&lo_scaled);\n    let hi_k = floor_rat(&hi_scaled);",
        check_cmd=["cargo", "test", "-p", "organon-numerics"],
    ),
    Mutant(
        id="M03",
        crate="organon-sbml",
        description="Skip SBML <functionDefinition> beta-inlining parameter substitution",
        rel_path="crates/organon-sbml/src/lib.rs",
        old_str="        return RawMathExpr::Call(fn_id, args);",
        new_str="        let _ = args; return RawMathExpr::Core(MathExpr::Unknown(fn_id));",
        check_cmd=["cargo", "test", "-p", "organon-sbml"],
    ),
    Mutant(
        id="M04",
        crate="organon-sym",
        description="Drop DAE AssignmentRule awareness in boundary positivity audit (reintroduces Teusink vATP false positive)",
        rel_path="crates/organon-sym/src/lib.rs",
        old_str="        for rv in &rule_vars {\n            rxn_env.insert((*rv).to_string(), Sign::Unknown);\n        }",
        new_str="        let _ = &rule_vars;",
        check_cmd=["cargo", "test", "-p", "organon-sym"],
    ),
    Mutant(
        id="M05",
        crate="organon-sym",
        description="Invert negative-edge color parity in Thomas Harary 2-coloring",
        rel_path="crates/organon-sym/src/lib.rs",
        old_str="let expected = if is_pos { cu } else { !cu };",
        new_str="let expected = cu; let _ = is_pos;",
        check_cmd=["cargo", "test", "-p", "organon-sym"],
    ),
    Mutant(
        id="M06",
        crate="organon-thermo",
        description="Drop internal-vs-exchange reaction partition in 2nd-Law Farkas audit",
        rel_path="crates/organon-ir/src/lib.rs",
        old_str="        if self.reactants.is_empty() || self.products.is_empty() {\n            return false;\n        }",
        new_str="        let _ = (self.reactants.is_empty(), self.products.is_empty());",
        check_cmd=["cargo", "test", "-p", "organon-thermo"],
    ),
    Mutant(
        id="M07",
        crate="organon-certgen",
        description="Break balanced NatBST midpoint recursion",
        rel_path="crates/organon-certgen/src/lib.rs",
        old_str="    let right = emit_balanced_nat_bst(&entries[mid + 1..], fmt_val);",
        new_str="    let right = \"NatBST.empty\".to_string();",
        check_cmd=["cargo", "test", "-p", "organon-certgen"],
    ),
    Mutant(
        id="M08",
        crate="organon-cert",
        description="Omit tcb_hash from .orgnc BLAKE3 seal (allows forged TCB hash)",
        rel_path="crates/organon-cert/src/lib.rs",
        old_str="        h.update(tcb_hash.as_bytes());",
        new_str="        let _ = &tcb_hash;",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
    Mutant(
        id="M09",
        crate="organon-cert",
        description="Allow vacuous all-zero conservation vector in .orgnc micro-checker",
        rel_path="crates/organon-cert/src/lib.rs",
        old_str="            if !c_map.values().any(|v| !v.is_zero()) {\n                return Err(\"TRIVIAL_ZERO_CONSERVATION_VECTOR\".to_string());\n            }",
        new_str="            let _ = c_map.is_empty();",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
    Mutant(
        id="M10",
        crate="organon-falsify",
        description="Skip QuickXplain splitting and return full assumption set instead of minimal MUS",
        rel_path="crates/organon-falsify/src/quickxplain.rs",
        old_str="    let Some(first_mus) = quickxplain(assumptions, &mut oracle) else {",
        new_str="    let Some(first_mus) = (if oracle(assumptions) { Some(assumptions.to_vec()) } else { None }) else {",
        check_cmd=["cargo", "test", "-p", "organon-falsify"],
    ),
    Mutant(
        id="M11",
        crate="organon-cegis",
        description="Invert cycle parity requirement in shortest_cycle_len_via (accept wrong-sign feedback)",
        rel_path="crates/organon-cegis/src/lib.rs",
        old_str="    let need_path_neg = if is_pos {\n        want_negative\n    } else {\n        !want_negative\n    };",
        new_str="    let _ = is_pos; let need_path_neg = !want_negative;",
        check_cmd=["cargo", "test", "-p", "organon-cegis"],
    ),
    Mutant(
        id="M12",
        crate="organon-oed",
        description="Ignore sensor half-width inflation in OED interval clique calculation",
        rel_path="crates/organon-oed/src/lib.rs",
        old_str="            events.push((p.lo - exp.sensor_half_width, 1));\n            events.push((p.hi + exp.sensor_half_width, -1));",
        new_str="            events.push((p.lo, 1));\n            events.push((p.hi, -1));",
        check_cmd=["cargo", "test", "-p", "organon-oed"],
    ),
    Mutant(
        id="M13",
        crate="organon-eval",
        description="Disable raw-string quote-smuggling defense in lexer_gate",
        rel_path="crates/organon-eval/src/lexer_gate.rs",
        old_str="        if b == b'r' && !prev_was_ident && i + 1 < len && bytes[i + 1] == b'#' {",
        new_str="        if false && b == b'r' && !prev_was_ident && i + 1 < len && bytes[i + 1] == b'#' {",
        check_cmd=["cargo", "test", "-p", "organon-eval", "--test", "redteam"],
    ),
    Mutant(
        id="M14",
        crate="OrganonKernel (Lean 4 TCB)",
        description="Break colDotTree zero-dot conservation check (accept nonzero dot)",
        rel_path="lean/src/OrganonKernel/LinearCert.lean",
        old_str="def isConservationCert (n : Nat) (cols : List SparseCol) (cTree : NatBST Int) : Bool :=\n  cols.all fun col =>\n    col.all (fun p => Nat.blt p.1 n) &&\n    (colDotTree cTree col == 0)",
        new_str="def isConservationCert (n : Nat) (cols : List SparseCol) (cTree : NatBST Int) : Bool :=\n  cols.all fun col =>\n    col.all (fun p => Nat.blt p.1 n) &&\n    true",
        check_cmd=["lake", "build", "OrganonKernel"],
        cwd="lean",
    ),
    Mutant(
        id="M15",
        crate="OrganonKernel.Data.NatBST",
        description="Swap left/right subtree branch in NatBST.get? binary search",
        rel_path="lean/src/OrganonKernel/Data/NatBST.lean",
        old_str="      match Nat.blt k key with\n      | true => l.get? k\n      | false => r.get? k",
        new_str="      match Nat.blt k key with\n      | true => r.get? k\n      | false => l.get? k",
        check_cmd=["lake", "build", "OrganonKernel", "OrganonDemos"],
        cwd="lean",
    ),
    Mutant(
        id="M16",
        crate="organon-cert",
        description="Disable Picard ODE multi-step junction continuity check in .orgnc micro-checker",
        rel_path="crates/organon-cert/src/lib.rs",
        old_str="                        if !prev[i].subset_of(&y_start[i]) {\n                            return Err(format!(\n                                \"PICARD_JUNCTION_DISCONTINUITY at step {} coord {}\",\n                                s_idx, i\n                            ));\n                        }",
        new_str="                        let _ = (&prev[i], &y_start[i]);",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
    Mutant(
        id="M17",
        crate="organon-cegis",
        description="Drop source-to-sink cascade closure bonus in Bio CEGIS MDL ranking",
        rel_path="crates/organon-cegis/src/lib.rs",
        old_str="                    let closure_bonus: u32 = if closes_source_to_sink { 3 } else { 0 };",
        new_str="                    let closure_bonus: u32 = 0;",
        check_cmd=["cargo", "test", "-p", "organon-cegis"],
    ),
    Mutant(
        id="M18",
        crate="OrganonDaemon (Layer 2)",
        description="Disable parsed-AST set_option heartbeat bypass guard inside OrganonDaemon",
        rel_path="lean/src/OrganonDaemon/Main.lean",
        old_str="    kind == `Lean.Parser.Command.set_option ||\n    ks.endsWith \".set_option\" ||\n    ks.endsWith \".setOption\" ||\n    args.any syntaxHasSetOption",
        new_str="    false",
        check_cmd=[
            "sh",
            "-c",
            "./scripts/build_lean.sh && cargo test -p organon-eval --test daemon_defense_in_depth",
        ],
    ),
    Mutant(
        id="M19",
        crate="organon-numerics",
        description="Zero out Order-2 Taylor-Picard (h^2/2)*L_f(F) term (breaks Order-2 accuracy & containment)",
        rel_path="crates/organon-numerics/src/lib.rs",
        old_str="    let h2half = h * h * BigRational::new(BigInt::one(), BigInt::from(2));",
        new_str="    let h2half = BigRational::zero(); let _ = h;",
        check_cmd=["cargo", "test", "-p", "organon-numerics"],
    ),
    Mutant(
        id="M20",
        crate="organon-numerics",
        description="Allow interval reciprocal inv() when denominator contains 0 (breaks rational ODE soundness)",
        rel_path="crates/organon-numerics/src/lib.rs",
        old_str="        if self.lo > zero || self.hi < zero {",
        new_str="        if self.lo >= zero || self.hi <= zero || true {",
        check_cmd=["cargo", "test", "-p", "organon-numerics"],
    ),
    Mutant(
        id="M21",
        crate="organon-sos",
        description="Accept negative diagonal pivot in exact rational LDL^T (would certify non-SOS polynomials!)",
        rel_path="crates/organon-sos/src/lib.rs",
        old_str="        if a[best_p][best_p].is_negative() {\n            return Err(\"Negative diagonal pivot in exact LDL^T (not PSD)\".to_string());\n        }",
        new_str="        if false && a[best_p][best_p].is_negative() {\n            return Err(\"Negative diagonal pivot in exact LDL^T (not PSD)\".to_string());\n        }",
        check_cmd=["cargo", "test", "-p", "organon-sos"],
    ),
    Mutant(
        id="M22",
        crate="organon-eval",
        description="Disable MAX_AST_DEPTH_EXCEEDED DoS guard in check_resource_limits",
        rel_path="crates/organon-eval/src/lib.rs",
        old_str="                if max_depth > limits.max_ast_depth {",
        new_str="                if false && max_depth > limits.max_ast_depth {",
        check_cmd=["cargo", "test", "-p", "organon-eval", "--test", "rlvr_chaos"],
    ),
    Mutant(
        id="M23",
        crate="organon-thermo",
        description="Skip Wegscheider detailed-balance tolerance threshold check",
        rel_path="crates/organon-certgen/src/sparse_rref.rs",
        old_str="        if all_known && log_prod.is_finite() && log_prod.abs() > log_tolerance {",
        new_str="        if false && all_known && log_prod.is_finite() && log_prod.abs() > log_tolerance {",
        check_cmd=["cargo", "test", "-p", "organon-thermo"],
    ),
    Mutant(
        id="M24",
        crate="OrganonKernel (Lean 4 TCB)",
        description="Drop Order-2 endpoint inclusion check in isCoupledStep2Cert",
        rel_path="lean/src/OrganonKernel/Dynamics/PicardNonlinear.lean",
        old_str="    decide (IntervalQ.subset hull2 bi) && decide (IntervalQ.subset end2 y1i)",
        new_str="    decide (IntervalQ.subset hull2 bi) && true",
        check_cmd=["lake", "build", "OrganonKernel"],
        cwd="lean",
    ),
    Mutant(
        id="M25",
        crate="organon-cellml",
        description="Disable SI incompatible-dimension addition check in CellML dimensional auditor",
        rel_path="crates/organon-cellml/src/lib.rs",
        old_str="                        if !c.same_physical_dim(&d) {",
        new_str="                        if false && !c.same_physical_dim(&d) {",
        check_cmd=["cargo", "test", "-p", "organon-cellml"],
    ),
    Mutant(
        id="M26",
        crate="organon-sos",
        description="Invert auto S-procedure multiplier sign (would subtract negative constraint!)",
        rel_path="crates/organon-sos/src/lib.rs",
        old_str="            &[(constraint_g.clone(), p_bi)],",
        new_str="            &[(constraint_g.clone(), -p_bi)],",
        check_cmd=["cargo", "test", "-p", "organon-sos"],
    ),
    Mutant(
        id="M27",
        crate="organon-thermo",
        description="Drop multi-compartment unequal-volume Wegscheider zero-false-positive guard",
        rel_path="crates/organon-thermo/src/lib.rs",
        old_str="        if comp_vols.windows(2).any(|w| w[0] != w[1]) {",
        new_str="        if false && comp_vols.windows(2).any(|w| w[0] != w[1]) {",
        check_cmd=["cargo", "test", "-p", "organon-thermo"],
    ),
    Mutant(
        id="M28",
        crate="organon-cert",
        description="Allow FWER union-bound budget overflow (sum(deltas) > alpha) in .orgnc micro-checker",
        rel_path="crates/organon-cert/src/lib.rs",
        old_str="            if sum > alpha_q {",
        new_str="            if false && sum > alpha_q {",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
    Mutant(
        id="M29",
        crate="OrganonKernel (Lean 4 TCB)",
        description="Drop sumList <= alpha check in OrganonKernel.Prob.isFwerBudgetCert",
        rel_path="lean/src/OrganonKernel/Prob/Concentration.lean",
        old_str="  decide (sumList deltas ≤ alpha)",
        new_str="  true",
        check_cmd=["lake", "build", "OrganonKernel"],
        cwd="lean",
    ),
    Mutant(
        id="M30",
        crate="organon-numerics",
        description="Drop Lagrange remainder term in Estrin exp_taylor6 enclosure",
        rel_path="crates/organon-numerics/src/lib.rs",
        old_str="        let rem = u_b * m.pow(7) * BigRational::new(BigInt::one(), BigInt::from(5040));\n        Ok(poly.expand(&rem))",
        new_str="        let _ = (u_b, m);\n        Ok(poly)",
        check_cmd=["cargo", "test", "-p", "organon-numerics"],
    ),
    Mutant(
        id="M31",
        crate="OrganonDaemon (Layer 2)",
        description="Disable pre-elaboration AST RCE gate (#eval / initialize / macro) inside OrganonDaemon",
        rel_path="lean/src/OrganonDaemon/Main.lean",
        old_str="    if let some fk := syntaxForbiddenMetaKind cmd then\n      viols := viols.push s!\"FORBIDDEN_COMMAND_AST:{fk}\"",
        new_str="    if false then\n      let _ := syntaxForbiddenMetaKind cmd",
        check_cmd=[
            "sh",
            "-c",
            "./scripts/build_lean.sh && cargo test -p organon-eval --test daemon_defense_in_depth",
        ],
    ),
    Mutant(
        id="M32",
        crate="OrganonDaemon (Layer 2)",
        description="Disable proof-aliasing baseEnv check inside OrganonDaemon",
        rel_path="lean/src/OrganonDaemon/Main.lean",
        old_str="  if baseEnv.contains candSol then",
        new_str="  if false && baseEnv.contains candSol then",
        check_cmd=[
            "sh",
            "-c",
            "./scripts/build_lean.sh && cargo test -p organon-eval --test daemon_defense_in_depth",
        ],
    ),
    Mutant(
        id="M33",
        crate="organon-cert",
        description="Replace checked_add with wrapping_add in canonical_mono (allows u32 wrap SOS forgery)",
        rel_path="crates/organon-cert/src/lib.rs",
        old_str="            *entry = entry\n                .checked_add(e)\n                .ok_or_else(|| format!(\"MONOMIAL_EXPONENT_OVERFLOW on var {}\", v))?;",
        new_str="            *entry = entry.wrapping_add(e);",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
    Mutant(
        id="M34",
        crate="organon-numerics",
        description="Silently zero out-of-bounds variable indices in eval_poly_interval_checked",
        rel_path="crates/organon-numerics/src/lib.rs",
        old_str="            let v_iv = box_iv\n                .get(var)\n                .ok_or_else(|| format!(\"POLY_VAR_OOB: var idx {} >= dim {}\", var, box_iv.len()))?;",
        new_str="            let zero_iv = RationalInterval::point(BigRational::zero());\n            let v_iv = box_iv.get(var).unwrap_or(&zero_iv);",
        check_cmd=["cargo", "test", "-p", "organon-cert"],
    ),
]


def main() -> None:
    env = {
        **os.environ,
        "PATH": f"{os.path.expanduser('~/.cargo/bin')}:{os.path.expanduser('~/.elan/bin')}:{os.environ.get('PATH', '')}",
    }
    results = []
    killed = 0
    survived = 0

    for m in MUTANTS:
        target = REPO_ROOT / m.rel_path
        orig = target.read_text(encoding="utf-8")
        if orig.count(m.old_str) != 1:
            print(f"[SKIP/ANCHOR_ERR] {m.id} ({m.crate}): anchor count={orig.count(m.old_str)}")
            sys.exit(2)

        mutated = orig.replace(m.old_str, m.new_str, 1)
        t0 = time.perf_counter()
        try:
            target.write_text(mutated, encoding="utf-8")
            proc = subprocess.run(
                m.check_cmd,
                cwd=str(REPO_ROOT / m.cwd),
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            dt = time.perf_counter() - t0
            status = "KILLED" if proc.returncode != 0 else "SURVIVED"
            if status == "KILLED":
                killed += 1
            else:
                survived += 1
            print(f"[{status:8s}] {m.id} ({m.crate:26s}) {dt:5.2f}s | {m.description}")
            results.append(
                {
                    "id": m.id,
                    "crate": m.crate,
                    "description": m.description,
                    "status": status,
                    "duration_s": round(dt, 2),
                }
            )
        finally:
            target.write_text(orig, encoding="utf-8")

    # Restore clean Lean build artifacts after any Lean source mutations
    subprocess.run(
        ["./scripts/build_lean.sh"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        check=True,
    )

    print(f"\nMUTATION_SUMMARY: KILLED={killed}/{len(MUTANTS)} SURVIVED={survived}")
    out_path = REPO_ROOT / "docs" / "mutation_audit_results.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    if survived > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
