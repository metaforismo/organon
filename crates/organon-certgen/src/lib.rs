//! Exact sparse conservation solver, LCM integer scaling, balanced `NatBST` emitter
//! (depth `≤ ⌈log₂(k+1)⌉`), and Lean 4 certificate emitters for `OrganonKernel`.

pub mod sparse_rref;

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};
pub use organon_ir::{parse_decimal_exact, DecimalParseError};
use organon_numerics::{CertifiedPicardStep, ExprQ, PolyQ};
use sparse_rref::sparse_exact_right_nullspace;

/// Scale a sparse rational stoichiometric network to exact integers via column-wise / global LCM.
/// Returns `(scaled_sparse_rxns_int, global_lcm_used)`.
pub fn scale_sparse_rxns_to_int(
    sparse_rxns_q: &[Vec<(usize, BigRational)>],
) -> (Vec<Vec<(usize, BigInt)>>, BigInt) {
    let mut lcm_den = BigInt::one();
    for rxn in sparse_rxns_q {
        for (_, q) in rxn {
            lcm_den = lcm_den.lcm(q.denom());
        }
    }
    let scale_q = BigRational::from_integer(lcm_den.clone());
    let scaled = sparse_rxns_q
        .iter()
        .map(|rxn| {
            rxn.iter()
                .map(|(idx, q)| (*idx, (q * &scale_q).to_integer()))
                .filter(|(_, v)| !v.is_zero())
                .collect()
        })
        .collect();
    (scaled, lcm_den)
}

/// Compute a primitive sparse integer basis for the exact left nullspace `ker(N^T)`
/// (`c^T · N = 0` for every reaction column) using sparse Markowitz fraction-free RREF.
/// Scales to 10,000+ reaction genome-scale models without dense matrix allocation.
pub fn sparse_left_nullspace_int(
    n_species: usize,
    sparse_rxns_int: &[Vec<(usize, BigInt)>],
) -> Vec<Vec<(usize, BigInt)>> {
    // Each reaction column of N is a row of N^T; right nullspace of N^T equals left nullspace of N!
    sparse_exact_right_nullspace(n_species, sparse_rxns_int)
}

/// Convert a sparse basis vector into a dense `Vec<BigInt>` of length `n_species`.
pub fn sparse_vec_to_dense(n_species: usize, sparse: &[(usize, BigInt)]) -> Vec<BigInt> {
    let mut out = vec![BigInt::zero(); n_species];
    for (idx, val) in sparse {
        if *idx < n_species {
            out[*idx] = val.clone();
        }
    }
    out
}

/// Emit a perfectly balanced `NatBST` (guaranteed depth `≤ ⌈log₂(k+1)⌉` inside Lean's kernel).
pub fn emit_balanced_nat_bst<T, F>(entries: &[(usize, T)], fmt_val: &F) -> String
where
    F: Fn(&T) -> String,
{
    if entries.is_empty() {
        return "NatBST.empty".to_string();
    }
    let mid = entries.len() / 2;
    let (k, ref v) = entries[mid];
    let left = emit_balanced_nat_bst(&entries[..mid], fmt_val);
    let right = emit_balanced_nat_bst(&entries[mid + 1..], fmt_val);
    format!("(NatBST.node {} ({}) {} {})", k, fmt_val(v), left, right)
}

pub fn sanitize_lean_ident(raw: &str) -> String {
    let mut s: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if s.is_empty() || s.chars().next().unwrap().is_ascii_digit() {
        s.insert_str(0, "M_");
    }
    s
}

/// Emit a zero-sorry Lean 4 module verified by `OrganonKernel.Bio.SparseCRNT` (`by decide`).
pub fn emit_sparse_crnt_module(
    model_id: &str,
    n_dyn: usize,
    sparse_rxns_int: &[Vec<(usize, BigInt)>],
    conservation_basis_sparse: &[Vec<(usize, BigInt)>],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.Bio.SparseCRNT\n\n");
    out.push_str("open OrganonKernel.Data OrganonKernel.LinearCert OrganonKernel.Bio\n\n");
    out.push_str(&format!("namespace Audit_{}\n\n", safe));

    const CHUNK_SIZE: usize = 40;
    let use_chunks = sparse_rxns_int.len() > CHUNK_SIZE;
    let n_chunks = if use_chunks {
        sparse_rxns_int.len().div_ceil(CHUNK_SIZE)
    } else {
        1
    };

    if !use_chunks {
        out.push_str("def sparseRxns : List SparseRxn := [\n");
        for (r_idx, rxn) in sparse_rxns_int.iter().enumerate() {
            let terms: Vec<String> = rxn
                .iter()
                .map(|(s, nu)| format!("({}, {})", s, nu))
                .collect();
            let comma = if r_idx + 1 < sparse_rxns_int.len() {
                ","
            } else {
                ""
            };
            out.push_str(&format!("  [{}]{}\n", terms.join(", "), comma));
        }
        out.push_str("]\n\n");
    } else {
        for (c_idx, chunk) in sparse_rxns_int.chunks(CHUNK_SIZE).enumerate() {
            out.push_str(&format!(
                "private def rxnChunk_{} : List SparseRxn := [\n",
                c_idx
            ));
            for (r_idx, rxn) in chunk.iter().enumerate() {
                let terms: Vec<String> = rxn
                    .iter()
                    .map(|(s, nu)| format!("({}, {})", s, nu))
                    .collect();
                let comma = if r_idx + 1 < chunk.len() { "," } else { "" };
                out.push_str(&format!("  [{}]{}\n", terms.join(", "), comma));
            }
            out.push_str("]\n\n");
        }
        // Right-associated append chain: rxnChunk_0 ++ (rxnChunk_1 ++ ... ++ rxnChunk_{m-1})
        let mut chain = format!("rxnChunk_{}", n_chunks - 1);
        for c_idx in (0..n_chunks - 1).rev() {
            chain = format!("(rxnChunk_{} ++ {})", c_idx, chain);
        }
        out.push_str(&format!(
            "def sparseRxns : List SparseRxn :=\n  {}\n\n",
            chain
        ));

        // Prove species-index bounds ONCE for the entire network (not K times!)
        for c_idx in 0..n_chunks {
            out.push_str(&format!(
                "private theorem rxns_bounded_chunk_{} :\n    isSparseColsBounded {} rxnChunk_{} = true := rfl\n\n",
                c_idx, n_dyn, c_idx
            ));
        }
        let mut b_proof = format!("rxns_bounded_chunk_{}", n_chunks - 1);
        for c_idx in (0..n_chunks - 1).rev() {
            b_proof = format!(
                "(isSparseColsBounded_append {} _ _ rxns_bounded_chunk_{} {})",
                n_dyn, c_idx, b_proof
            );
        }
        out.push_str(&format!(
            "theorem rxns_bounded :\n    isSparseColsBounded {} sparseRxns = true :=\n  {}\n\n",
            n_dyn, b_proof
        ));
    }

    for (k, c_sparse) in conservation_basis_sparse.iter().enumerate() {
        let mut nz: Vec<(usize, BigInt)> = c_sparse
            .iter()
            .filter(|(_, v)| !v.is_zero())
            .cloned()
            .collect();
        nz.sort_by_key(|(i, _)| *i);
        let bst = emit_balanced_nat_bst(&nz, &|v: &BigInt| v.to_string());
        out.push_str(&format!(
            "def consTree_{} : NatBST Int :=\n  {}\n\n",
            k, bst
        ));
        if !use_chunks {
            out.push_str(&format!(
                "theorem cons_cert_{} :\n    isSparseConservationCert {} sparseRxns consTree_{} = true := rfl\n\n",
                k, n_dyn, k
            ));
            out.push_str(&format!(
                "theorem cons_law_{} (v : Nat → Int) :\n    sumFin {} (fun i => consTree_{}.getD i.val 0 * sparseMatVec (applyWeights sparseRxns v 0) i.val) = 0 :=\n  sparse_conservation_for_all_kinetics {} sparseRxns consTree_{} cons_cert_{} v\n\n",
                k, n_dyn, k, n_dyn, k, k
            ));
        } else {
            for c_idx in 0..n_chunks {
                out.push_str(&format!(
                    "private theorem cons_dot_{}_chunk_{} :\n    isZeroDotCert rxnChunk_{} consTree_{} = true := rfl\n\n",
                    k, c_idx, c_idx, k
                ));
            }
            let mut proof = format!("cons_dot_{}_chunk_{}", k, n_chunks - 1);
            for c_idx in (0..n_chunks - 1).rev() {
                proof = format!(
                    "(isZeroDotCert_append _ _ consTree_{} cons_dot_{}_chunk_{} {})",
                    k, k, c_idx, proof
                );
            }
            out.push_str(&format!(
                "theorem cons_dot_{} :\n    isZeroDotCert sparseRxns consTree_{} = true :=\n  {}\n\n",
                k, k, proof
            ));
            out.push_str(&format!(
                "theorem cons_law_{} (v : Nat → Int) :\n    sumFin {} (fun i => consTree_{}.getD i.val 0 * sparseMatVec (applyWeights sparseRxns v 0) i.val) = 0 :=\n  sparse_conservation_of_bounded_and_zeroDot {} sparseRxns consTree_{} rxns_bounded cons_dot_{} v\n\n",
                k, n_dyn, k, n_dyn, k, k
            ));
        }
    }

    out.push_str(&format!("end Audit_{}\n", safe));
    out
}

/// Emit a zero-sorry Lean 4 module for `OrganonKernel.LinearCert` 2nd-Law thermodynamic certificate.
pub fn emit_thermo_potential_module(
    model_id: &str,
    n_dyn: usize,
    irrev_sparse_int: &[Vec<(usize, BigInt)>],
    mu_sparse: &[(usize, BigInt)],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.LinearCert\n\n");
    out.push_str("open OrganonKernel.Data OrganonKernel.LinearCert\n\n");
    out.push_str(&format!("namespace Thermo_{}\n\n", safe));

    out.push_str("def irrevRxns : List SparseCol := [\n");
    for (r_idx, rxn) in irrev_sparse_int.iter().enumerate() {
        let terms: Vec<String> = rxn
            .iter()
            .map(|(s, nu)| format!("({}, {})", s, nu))
            .collect();
        let comma = if r_idx + 1 < irrev_sparse_int.len() {
            ","
        } else {
            ""
        };
        out.push_str(&format!("  [{}]{}\n", terms.join(", "), comma));
    }
    out.push_str("]\n\n");

    let mut nz: Vec<(usize, BigInt)> = mu_sparse
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .cloned()
        .collect();
    nz.sort_by_key(|(i, _)| *i);
    let mu_bst = emit_balanced_nat_bst(&nz, &|v: &BigInt| v.to_string());
    out.push_str(&format!("def muTree : NatBST Int :=\n  {}\n\n", mu_bst));
    out.push_str(&format!(
        "theorem thermo_cert : isThermoPotentialCert {} irrevRxns muTree = true := by\n  decide\n\n",
        n_dyn
    ));
    out.push_str(&format!(
        "theorem no_futile_cycles (colsW : List (SparseCol × Int))\n    (hSub : ∀ cw ∈ colsW, cw.1 ∈ irrevRxns)\n    (hNN : ∀ cw ∈ colsW, 0 ≤ cw.2)\n    (hPos : ∃ cw ∈ colsW, 0 < cw.2)\n    (hSS : ∀ i : Fin {}, sparseMatVec colsW i.val = 0) : False :=\n  no_perpetual_motion_cycle {} irrevRxns muTree thermo_cert colsW hSub hNN hPos hSS\n\n",
        n_dyn, n_dyn
    ));
    out.push_str(&format!("end Thermo_{}\n", safe));
    out
}

/// Emit a zero-sorry Lean 4 module for `OrganonKernel.Bio.Thomas` (DAG or No-Negative-Cycle).
pub fn emit_thomas_module(
    model_id: &str,
    edges: &[(usize, usize, bool)],
    is_dag: bool,
    no_neg_cycles: bool,
    scc_rank: &[usize],
    harary_color: &[bool],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.Bio.Thomas\n\n");
    out.push_str("open OrganonKernel.Data OrganonKernel.Bio\n\n");
    out.push_str(&format!("namespace Thomas_{}\n\n", safe));

    out.push_str("def interactionEdges : List SignedEdge := [\n");
    for (idx, &(u, v, pos)) in edges.iter().enumerate() {
        let sign = if pos { "EdgeSign.pos" } else { "EdgeSign.neg" };
        let comma = if idx + 1 < edges.len() { "," } else { "" };
        out.push_str(&format!(
            "  {{ src := {}, dst := {}, sign := {} }}{}\n",
            u, v, sign, comma
        ));
    }
    out.push_str("]\n\n");

    let rank_entries: Vec<(usize, usize)> = scc_rank.iter().copied().enumerate().collect();
    let rank_bst = emit_balanced_nat_bst(&rank_entries, &|r: &usize| r.to_string());
    out.push_str(&format!("def rankTree : NatBST Nat :=\n  {}\n\n", rank_bst));

    if is_dag {
        out.push_str(
            "theorem dag_cert : isDagCert interactionEdges rankTree = true := by\n  decide\n\n",
        );
        out.push_str(
            "theorem no_cycles (u : Nat) (e : SignedEdge) (es : List SignedEdge)\n    (h : ValidPath interactionEdges u u (e :: es)) : False :=\n  no_nonempty_cycle_of_dag interactionEdges rankTree dag_cert u e es h\n\n",
        );
    } else if no_neg_cycles {
        let col_entries: Vec<(usize, bool)> = harary_color.iter().copied().enumerate().collect();
        let col_bst = emit_balanced_nat_bst(&col_entries, &|b: &bool| b.to_string());
        out.push_str(&format!(
            "def colorTree : NatBST Bool :=\n  {}\n\n",
            col_bst
        ));
        out.push_str(
            "theorem no_neg_cycle_cert :\n    isNoNegCycleCert interactionEdges rankTree colorTree = true := by\n  decide\n\n",
        );
        out.push_str(
            "theorem no_sustained_oscillations (u : Nat) (p : List SignedEdge)\n    (h : ValidPath interactionEdges u u p) : pathSign p = true :=\n  no_negative_directed_cycle interactionEdges rankTree colorTree no_neg_cycle_cert u p h\n\n",
        );
    }

    out.push_str(&format!("end Thomas_{}\n", safe));
    out
}

/// Emit a zero-sorry Lean 4 module for `OrganonKernel.LinearCert.isBuckinghamPiCert`.
pub fn emit_buckingham_pi_module(
    model_id: &str,
    group_name: &str,
    quantities: &[([i64; 7], i64)],
) -> String {
    let safe = sanitize_lean_ident(&format!("{}_{}", model_id, group_name));
    let mut out = String::new();
    out.push_str("import OrganonKernel.LinearCert\n\n");
    out.push_str("open OrganonKernel.LinearCert\n\n");
    out.push_str(&format!("namespace Buckingham_{}\n\n", safe));
    out.push_str("def piGroup : List (SparseCol × Int) := [\n");
    for (idx, (dims, exp)) in quantities.iter().enumerate() {
        let entries: Vec<String> = dims
            .iter()
            .enumerate()
            .filter(|(_, &v)| v != 0)
            .map(|(d, v)| format!("({}, {})", d, v))
            .collect();
        let comma = if idx + 1 < quantities.len() { "," } else { "" };
        out.push_str(&format!("  ([{}], ({})){}", entries.join(", "), exp, comma));
        out.push('\n');
    }
    out.push_str("]\n\n");
    out.push_str(
        "theorem pi_dimensionless : ∀ d : Fin 7, sparseMatVec piGroup d.val = 0 :=\n  buckingham_pi_dimensionless piGroup (by decide)\n\n",
    );
    out.push_str(&format!("end Buckingham_{}\n", safe));
    out
}

/// Emit a zero-sorry Lean 4 module for `OrganonKernel.Dynamics.PicardNonlinear`.
pub fn emit_picard_trajectory_module(
    model_id: &str,
    rhs: &[PolyQ],
    steps: &[CertifiedPicardStep],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.Dynamics.PicardNonlinear\n\n");
    out.push_str(
        "open OrganonKernel OrganonKernel.Dynamics OrganonKernel.Dynamics.IntervalArith\n\n",
    );
    out.push_str(&format!("namespace Picard_{}\n\n", safe));
    out.push_str(
        "private def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : ExactRat := ⟨n, d, h⟩\n",
    );
    out.push_str("private def mkI (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)\n    (h1 : 0 < d1 := by decide) (h2 : 0 < d2 := by decide)\n    (hv : mkQ n1 d1 h1 ≤ mkQ n2 d2 h2 := by decide) : IntervalQ :=\n  ⟨mkQ n1 d1 h1, mkQ n2 d2 h2, hv⟩\n\n");

    let fmt_rat = |q: &BigRational| format!("mkQ ({}) {}", q.numer(), q.denom());
    let fmt_iv = |lo: &BigRational, hi: &BigRational| {
        format!(
            "mkI ({}) {} ({}) {}",
            lo.numer(),
            lo.denom(),
            hi.numer(),
            hi.denom()
        )
    };

    out.push_str("def odeRhs : List PolyQ := [\n");
    for (idx, poly) in rhs.iter().enumerate() {
        let terms: Vec<String> = poly
            .iter()
            .map(|(mono, c)| {
                let ms: Vec<String> = mono
                    .iter()
                    .map(|(v, e)| format!("({}, {})", v, e))
                    .collect();
                format!("([{}], {})", ms.join(", "), fmt_rat(c))
            })
            .collect();
        let comma = if idx + 1 < rhs.len() { "," } else { "" };
        out.push_str(&format!("  [{}]{}\n", terms.join(", "), comma));
    }
    out.push_str("]\n\n");

    for (idx, st) in steps.iter().enumerate() {
        let ys: Vec<String> = st.y_start.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        let ap: Vec<String> = st
            .apriori_box
            .iter()
            .map(|iv| fmt_iv(&iv.lo, &iv.hi))
            .collect();
        let ye: Vec<String> = st.y_end.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        out.push_str(&format!(
            "def st_{} : CoupledPicardStep :=\n  {{ yStart := [{}], aprioriBox := [{}], yEnd := [{}], h := {}, hh := by decide }}\n\n",
            idx,
            ys.join(", "),
            ap.join(", "),
            ye.join(", "),
            fmt_rat(&st.h),
        ));
        out.push_str(&format!(
            "theorem step_{}_cert : isCoupledStepCert odeRhs st_{} = true := by decide\n\n",
            idx, idx
        ));
    }

    for idx in 0..steps.len().saturating_sub(1) {
        out.push_str(&format!(
            "theorem junc_{}_cert : ((st_{}.yEnd.length == st_{}.yStart.length) && ((List.range st_{}.yEnd.length).all fun i => decide (IntervalQ.subset (boxAt st_{}.yEnd i) (boxAt st_{}.yStart i)))) = true := by decide\n\n",
            idx, idx, idx + 1, idx, idx, idx + 1
        ));
    }

    if steps.is_empty() {
        out.push_str("def trajectorySteps : List CoupledPicardStep := []\n\n");
    } else if steps.len() == 1 {
        out.push_str("def trajectorySteps : List CoupledPicardStep := [st_0]\n\n");
        out.push_str(
            "theorem trajectory_certified : isCoupledTrajectoryCert odeRhs trajectorySteps = true :=\n  step_0_cert\n\n",
        );
    } else {
        let k = steps.len();
        out.push_str(&format!(
            "private def tailSteps_{} : List CoupledPicardStep := [st_{}]\n",
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            out.push_str(&format!(
                "private def tailSteps_{} : List CoupledPicardStep := st_{} :: tailSteps_{}\n",
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str("\ndef trajectorySteps : List CoupledPicardStep := tailSteps_0\n\n");
        out.push_str(&format!(
            "theorem tail_{} : isCoupledTrajectoryCert odeRhs tailSteps_{} = true := step_{}_cert\n",
            k - 1,
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            let rest = if idx + 2 < k {
                format!("tailSteps_{}", idx + 2)
            } else {
                "[]".to_string()
            };
            out.push_str(&format!(
                "theorem tail_{} : isCoupledTrajectoryCert odeRhs tailSteps_{} = true :=\n  isCoupledTrajectoryCert_cons_of_parts odeRhs st_{} st_{} {} step_{}_cert junc_{}_cert tail_{}\n",
                idx,
                idx,
                idx,
                idx + 1,
                rest,
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str(
            "\ntheorem trajectory_certified : isCoupledTrajectoryCert odeRhs trajectorySteps = true :=\n  tail_0\n\n",
        );
    }
    out.push_str(&format!("end Picard_{}\n", safe));
    out
}

/// Emit a compositional zero-sorry Lean 4 module for **Order-2 Taylor-Picard** trajectories
/// (`OrganonKernel.Dynamics.IntervalArith.isCoupledTrajectory2Cert`).
/// Proves each step and junction individually and composes them via `isCoupledTrajectory2Cert_cons_of_parts`
/// so even 100+ nonlinear steps verify cleanly under default 200,000 heartbeats.
pub fn emit_picard2_trajectory_module(
    model_id: &str,
    rhs: &[PolyQ],
    steps: &[CertifiedPicardStep],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.Dynamics.PicardNonlinear\n\n");
    out.push_str(
        "open OrganonKernel OrganonKernel.Dynamics OrganonKernel.Dynamics.IntervalArith\n\n",
    );
    out.push_str(&format!("namespace Picard2_{}\n\n", safe));
    out.push_str(
        "private def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : ExactRat := ⟨n, d, h⟩\n",
    );
    out.push_str("private def mkI (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)\n    (h1 : 0 < d1 := by decide) (h2 : 0 < d2 := by decide)\n    (hv : mkQ n1 d1 h1 ≤ mkQ n2 d2 h2 := by decide) : IntervalQ :=\n  ⟨mkQ n1 d1 h1, mkQ n2 d2 h2, hv⟩\n\n");

    let fmt_rat = |q: &BigRational| format!("mkQ ({}) {}", q.numer(), q.denom());
    let fmt_iv = |lo: &BigRational, hi: &BigRational| {
        format!(
            "mkI ({}) {} ({}) {}",
            lo.numer(),
            lo.denom(),
            hi.numer(),
            hi.denom()
        )
    };

    out.push_str("def odeRhs : List PolyQ := [\n");
    for (idx, poly) in rhs.iter().enumerate() {
        let terms: Vec<String> = poly
            .iter()
            .map(|(mono, c)| {
                let ms: Vec<String> = mono
                    .iter()
                    .map(|(v, e)| format!("({}, {})", v, e))
                    .collect();
                format!("([{}], {})", ms.join(", "), fmt_rat(c))
            })
            .collect();
        let comma = if idx + 1 < rhs.len() { "," } else { "" };
        out.push_str(&format!("  [{}]{}\n", terms.join(", "), comma));
    }
    out.push_str("]\n\n");

    for (idx, st) in steps.iter().enumerate() {
        let ys: Vec<String> = st.y_start.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        let ap: Vec<String> = st
            .apriori_box
            .iter()
            .map(|iv| fmt_iv(&iv.lo, &iv.hi))
            .collect();
        let ye: Vec<String> = st.y_end.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        out.push_str(&format!(
            "def st_{} : CoupledPicardStep :=\n  {{ yStart := [{}], aprioriBox := [{}], yEnd := [{}], h := {}, hh := by decide }}\n\n",
            idx,
            ys.join(", "),
            ap.join(", "),
            ye.join(", "),
            fmt_rat(&st.h),
        ));
        out.push_str(&format!(
            "theorem step_{}_cert : isCoupledStep2Cert odeRhs st_{} = true := by decide\n\n",
            idx, idx
        ));
    }

    for idx in 0..steps.len().saturating_sub(1) {
        out.push_str(&format!(
            "theorem junc_{}_cert : ((st_{}.yEnd.length == st_{}.yStart.length) && ((List.range st_{}.yEnd.length).all fun i => decide (IntervalQ.subset (boxAt st_{}.yEnd i) (boxAt st_{}.yStart i)))) = true := by decide\n\n",
            idx, idx, idx + 1, idx, idx, idx + 1
        ));
    }

    if steps.is_empty() {
        out.push_str("def trajectorySteps : List CoupledPicardStep := []\n\n");
        out.push_str(
            "theorem trajectory_certified : isCoupledTrajectory2Cert odeRhs trajectorySteps = true := rfl\n\n",
        );
    } else if steps.len() == 1 {
        out.push_str("def trajectorySteps : List CoupledPicardStep := [st_0]\n\n");
        out.push_str(
            "theorem trajectory_certified : isCoupledTrajectory2Cert odeRhs trajectorySteps = true :=\n  step_0_cert\n\n",
        );
    } else {
        let k = steps.len();
        out.push_str(&format!(
            "private def tailSteps_{} : List CoupledPicardStep := [st_{}]\n",
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            out.push_str(&format!(
                "private def tailSteps_{} : List CoupledPicardStep := st_{} :: tailSteps_{}\n",
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str("\ndef trajectorySteps : List CoupledPicardStep := tailSteps_0\n\n");
        out.push_str(&format!(
            "theorem tail_{} : isCoupledTrajectory2Cert odeRhs tailSteps_{} = true := step_{}_cert\n",
            k - 1,
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            let rest = if idx + 2 < k {
                format!("tailSteps_{}", idx + 2)
            } else {
                "[]".to_string()
            };
            out.push_str(&format!(
                "theorem tail_{} : isCoupledTrajectory2Cert odeRhs tailSteps_{} = true :=\n  isCoupledTrajectory2Cert_cons_of_parts odeRhs st_{} st_{} {} step_{}_cert junc_{}_cert tail_{}\n",
                idx,
                idx,
                idx,
                idx + 1,
                rest,
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str(
            "\ntheorem trajectory_certified : isCoupledTrajectory2Cert odeRhs trajectorySteps = true :=\n  tail_0\n\n",
        );
    }

    out.push_str(&format!("end Picard2_{}\n", safe));
    out
}

fn fmt_lean_expr_q(expr: &ExprQ) -> String {
    match expr {
        ExprQ::Const { value } => {
            format!("ExprQ.const (mkQ ({}) {})", value.numer(), value.denom())
        }
        ExprQ::Var { idx } => format!("ExprQ.var {}", idx),
        ExprQ::Add { a, b } => format!(
            "ExprQ.add ({}) ({})",
            fmt_lean_expr_q(a),
            fmt_lean_expr_q(b)
        ),
        ExprQ::Sub { a, b } => format!(
            "ExprQ.sub ({}) ({})",
            fmt_lean_expr_q(a),
            fmt_lean_expr_q(b)
        ),
        ExprQ::Mul { a, b } => format!(
            "ExprQ.mul ({}) ({})",
            fmt_lean_expr_q(a),
            fmt_lean_expr_q(b)
        ),
        ExprQ::Pow { a, exp } => format!("ExprQ.pow ({}) {}", fmt_lean_expr_q(a), exp),
        ExprQ::Div { a, b } => format!(
            "ExprQ.div ({}) ({})",
            fmt_lean_expr_q(a),
            fmt_lean_expr_q(b)
        ),
        ExprQ::Sin { a } => format!("ExprQ.sin ({})", fmt_lean_expr_q(a)),
        ExprQ::Cos { a } => format!("ExprQ.cos ({})", fmt_lean_expr_q(a)),
        ExprQ::Exp { a } => format!("ExprQ.exp ({})", fmt_lean_expr_q(a)),
    }
}

/// Emit a compositional zero-sorry Lean 4 module for general nonlinear (`div`/`sin`/`cos`/`exp`)
/// Picard trajectories (`OrganonKernel.Dynamics.IntervalArith.isCoupledExprTrajectoryCert`).
pub fn emit_expr_picard_trajectory_module(
    model_id: &str,
    rhs: &[ExprQ],
    steps: &[CertifiedPicardStep],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let mut out = String::new();
    out.push_str("import OrganonKernel.Dynamics.PicardNonlinear\n\n");
    out.push_str(
        "open OrganonKernel OrganonKernel.Dynamics OrganonKernel.Dynamics.IntervalArith\n\n",
    );
    out.push_str(&format!("namespace ExprPicard_{}\n\n", safe));
    out.push_str(
        "private def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : ExactRat := ⟨n, d, h⟩\n",
    );
    out.push_str("private def mkI (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat)\n    (h1 : 0 < d1 := by decide) (h2 : 0 < d2 := by decide)\n    (hv : mkQ n1 d1 h1 ≤ mkQ n2 d2 h2 := by decide) : IntervalQ :=\n  ⟨mkQ n1 d1 h1, mkQ n2 d2 h2, hv⟩\n\n");

    let fmt_rat = |q: &BigRational| format!("mkQ ({}) {}", q.numer(), q.denom());
    let fmt_iv = |lo: &BigRational, hi: &BigRational| {
        format!(
            "mkI ({}) {} ({}) {}",
            lo.numer(),
            lo.denom(),
            hi.numer(),
            hi.denom()
        )
    };

    out.push_str("def odeRhs : List ExprQ := [\n");
    for (idx, expr) in rhs.iter().enumerate() {
        let comma = if idx + 1 < rhs.len() { "," } else { "" };
        out.push_str(&format!("  {}{}\n", fmt_lean_expr_q(expr), comma));
    }
    out.push_str("]\n\n");

    for (idx, st) in steps.iter().enumerate() {
        let ys: Vec<String> = st.y_start.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        let ap: Vec<String> = st
            .apriori_box
            .iter()
            .map(|iv| fmt_iv(&iv.lo, &iv.hi))
            .collect();
        let ye: Vec<String> = st.y_end.iter().map(|iv| fmt_iv(&iv.lo, &iv.hi)).collect();
        out.push_str(&format!(
            "def st_{} : CoupledPicardStep :=\n  {{ yStart := [{}], aprioriBox := [{}], yEnd := [{}], h := {}, hh := by decide }}\n\n",
            idx,
            ys.join(", "),
            ap.join(", "),
            ye.join(", "),
            fmt_rat(&st.h),
        ));
        out.push_str(&format!(
            "theorem step_{}_cert : isCoupledExprStepCert odeRhs st_{} = true := by decide\n\n",
            idx, idx
        ));
    }

    for idx in 0..steps.len().saturating_sub(1) {
        out.push_str(&format!(
            "theorem junc_{}_cert : ((st_{}.yEnd.length == st_{}.yStart.length) && ((List.range st_{}.yEnd.length).all fun i => decide (IntervalQ.subset (boxAt st_{}.yEnd i) (boxAt st_{}.yStart i)))) = true := by decide\n\n",
            idx, idx, idx + 1, idx, idx, idx + 1
        ));
    }

    if steps.is_empty() {
        out.push_str("def trajectorySteps : List CoupledPicardStep := []\n\n");
        out.push_str(
            "theorem trajectory_certified : isCoupledExprTrajectoryCert odeRhs trajectorySteps = true := rfl\n\n",
        );
    } else if steps.len() == 1 {
        out.push_str("def trajectorySteps : List CoupledPicardStep := [st_0]\n\n");
        out.push_str(
            "theorem trajectory_certified : isCoupledExprTrajectoryCert odeRhs trajectorySteps = true :=\n  step_0_cert\n\n",
        );
    } else {
        let k = steps.len();
        out.push_str(&format!(
            "private def tailSteps_{} : List CoupledPicardStep := [st_{}]\n",
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            out.push_str(&format!(
                "private def tailSteps_{} : List CoupledPicardStep := st_{} :: tailSteps_{}\n",
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str("\ndef trajectorySteps : List CoupledPicardStep := tailSteps_0\n\n");
        out.push_str(&format!(
            "theorem tail_{} : isCoupledExprTrajectoryCert odeRhs tailSteps_{} = true := step_{}_cert\n",
            k - 1,
            k - 1,
            k - 1
        ));
        for idx in (0..k - 1).rev() {
            let rest = if idx + 2 < k {
                format!("tailSteps_{}", idx + 2)
            } else {
                "[]".to_string()
            };
            out.push_str(&format!(
                "theorem tail_{} : isCoupledExprTrajectoryCert odeRhs tailSteps_{} = true :=\n  isCoupledExprTrajectoryCert_cons_of_parts odeRhs st_{} st_{} {} step_{}_cert junc_{}_cert tail_{}\n",
                idx,
                idx,
                idx,
                idx + 1,
                rest,
                idx,
                idx,
                idx + 1
            ));
        }
        out.push_str(
            "\ntheorem trajectory_certified : isCoupledExprTrajectoryCert odeRhs trajectorySteps = true :=\n  tail_0\n\n",
        );
    }

    out.push_str(&format!("end ExprPicard_{}\n", safe));
    out
}

/// Emit a zero-sorry Lean 4 module for `OrganonKernel.Poly.PositivstellensatzCert` (SOS / Lyapunov / CBF).
#[allow(clippy::type_complexity)]
pub fn emit_sos_module(
    model_id: &str,
    target: &[(Vec<(usize, u32)>, BigInt)],
    s0: &[(BigInt, Vec<(Vec<(usize, u32)>, BigInt)>)],
    ineq_terms: &[(
        Vec<(BigInt, Vec<(Vec<(usize, u32)>, BigInt)>)>,
        Vec<(Vec<(usize, u32)>, BigInt)>,
    )],
    eq_terms: &[(
        Vec<(Vec<(usize, u32)>, BigInt)>,
        Vec<(Vec<(usize, u32)>, BigInt)>,
    )],
) -> String {
    let safe = sanitize_lean_ident(model_id);
    let fmt_mono = |m: &[(usize, u32)]| -> String {
        let parts: Vec<String> = m.iter().map(|(v, e)| format!("({}, {})", v, e)).collect();
        format!("[{}]", parts.join(", "))
    };
    let fmt_poly = |p: &[(Vec<(usize, u32)>, BigInt)]| -> String {
        let parts: Vec<String> = p
            .iter()
            .map(|(m, c)| format!("({}, ({}))", fmt_mono(m), c))
            .collect();
        format!("[{}]", parts.join(", "))
    };
    let fmt_sos = |s: &[(BigInt, Vec<(Vec<(usize, u32)>, BigInt)>)]| -> String {
        let parts: Vec<String> = s
            .iter()
            .map(|(w, q)| format!("(({}), {})", w, fmt_poly(q)))
            .collect();
        format!("[{}]", parts.join(", "))
    };

    let mut out = String::new();
    out.push_str("import OrganonKernel.Poly.SOS\n\n");
    out.push_str("open OrganonKernel.Poly\n\n");
    out.push_str(&format!("namespace SOS_{}\n\n", safe));
    out.push_str(&format!(
        "def targetPoly : Poly := {}\n\n",
        fmt_poly(target)
    ));
    out.push_str("def sosCert : PositivstellensatzCert := {\n");
    out.push_str(&format!("  s0 := {},\n", fmt_sos(s0)));
    let ineq_str: Vec<String> = ineq_terms
        .iter()
        .map(|(si, gi)| format!("({}, {})", fmt_sos(si), fmt_poly(gi)))
        .collect();
    out.push_str(&format!("  ineqTerms := [{}],\n", ineq_str.join(", ")));
    let eq_str: Vec<String> = eq_terms
        .iter()
        .map(|(lam, hj)| format!("({}, {})", fmt_poly(lam), fmt_poly(hj)))
        .collect();
    out.push_str(&format!("  eqTerms := [{}]\n", eq_str.join(", ")));
    out.push_str("}\n\n");
    out.push_str(
        "theorem sos_cert_valid : isPositivstellensatzCert targetPoly sosCert = true := by\n  decide\n\n",
    );
    out.push_str(
        "/-- Universal non-negativity over EVERY ordered commutative ring `R` (universe-polymorphic, covering `ℤⁿ`, `ℚⁿ`, and `ℝⁿ`). -/\n\
         theorem target_nonneg_ring.{u} {R : Type u} [OrderedCommRing R] (env : Nat → R)\n\
         \x20   (hIneq : ∀ t ∈ sosCert.ineqTerms, OrderedCommRing.le OrderedCommRing.zero (evalPolyR env t.2))\n\
         \x20   (hEq : ∀ t ∈ sosCert.eqTerms, OrderedCommRing.equiv (evalPolyR env t.2) OrderedCommRing.zero) :\n\
         \x20   OrderedCommRing.le OrderedCommRing.zero (evalPolyR env targetPoly) :=\n\
         \x20 positivstellensatz_sound_ring targetPoly sosCert sos_cert_valid env hIneq hEq\n\n",
    );
    out.push_str(
        "/-- Exact rational non-negativity over all `x ∈ ℚⁿ` (dense in `ℝⁿ`). -/\n\
         theorem target_nonneg_rat (env : Nat → OrganonKernel.ExactRat)\n\
         \x20   (hIneq : ∀ t ∈ sosCert.ineqTerms, OrganonKernel.ExactRat.zero ≤ evalPolyR env t.2)\n\
         \x20   (hEq : ∀ t ∈ sosCert.eqTerms, OrganonKernel.ExactRat.eq (evalPolyR env t.2) OrganonKernel.ExactRat.zero) :\n\
         \x20   OrganonKernel.ExactRat.zero ≤ evalPolyR env targetPoly :=\n\
         \x20 positivstellensatz_sound_rat targetPoly sosCert sos_cert_valid env hIneq hEq\n\n",
    );
    out.push_str(
        "theorem target_nonneg (env : Nat → Int)\n    (hIneq : ∀ t ∈ sosCert.ineqTerms, 0 ≤ evalPoly env t.2)\n    (hEq : ∀ t ∈ sosCert.eqTerms, evalPoly env t.2 = 0) :\n    0 ≤ evalPoly env targetPoly :=\n  positivstellensatz_sound targetPoly sosCert sos_cert_valid env hIneq hEq\n\n",
    );
    out.push_str(&format!("end SOS_{}\n", safe));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_left_nullspace_michaelis_menten() {
        // E(0) + S(1) <-> ES(2) -> E(0) + P(3)
        let rxns = vec![
            vec![
                (0, BigInt::from(-1)),
                (1, BigInt::from(-1)),
                (2, BigInt::from(1)),
            ],
            vec![
                (0, BigInt::from(1)),
                (1, BigInt::from(1)),
                (2, BigInt::from(-1)),
            ],
            vec![
                (0, BigInt::from(1)),
                (2, BigInt::from(-1)),
                (3, BigInt::from(1)),
            ],
        ];
        let basis = sparse_left_nullspace_int(4, &rxns);
        assert_eq!(basis.len(), 2); // E + ES = const, S + ES + P = const
        for c in &basis {
            let dense = sparse_vec_to_dense(4, c);
            for rxn in &rxns {
                let dot: BigInt = rxn.iter().map(|(s, nu)| &dense[*s] * nu).sum();
                assert!(dot.is_zero());
            }
        }
    }

    #[test]
    fn balanced_nat_bst_preserves_every_left_and_right_subtree_entry() {
        let entries: Vec<(usize, i64)> = (0..15).map(|i| (i * 3, (i as i64) * 10 + 1)).collect();
        let bst = emit_balanced_nat_bst(&entries, &|v| v.to_string());
        for (k, v) in &entries {
            let needle = format!("(NatBST.node {} ({})", k, v);
            assert!(
                bst.contains(&needle),
                "Missing key/value ({}, {}) in emitted NatBST: {}",
                k,
                v,
                bst
            );
        }
    }
}
