//! Exact rational Farkas Dichotomy Solver for the 2nd Law of Thermodynamics
//! using Phase-I Simplex over `BigRational` with Bland's anti-cycling rule.
//!
//! CRITICAL BIOCHEMICAL SAFEGUARD:
//! `audit_model_second_law` strictly partitions **closed internal irreversible reactions**
//! (all reactants & products dynamic, non-empty on both sides, nonzero net stoichiometry)
//! from **boundary-driven / open-system exchange reactions** so valid open living networks
//! coupled to external chemostats (e.g. clamped ATP/glucose) are NEVER falsely flagged
//! as perpetual motion machines!

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use organon_certgen::sparse_rref::{
    audit_wegscheider_from_cycles, sparse_exact_right_nullspace, WegscheiderViolation,
};
use organon_ir::{MathExpr, Reaction, ScientificModel, Species, SpeciesRole};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum FarkasThermoVerdict {
    /// 2nd Law SATISFIED: exact integer chemical potentials `μ ∈ ℤ^n` satisfy `μᵀ · N_j < 0`
    /// for every closed internal irreversible reaction `j`.
    ThermodynamicallyConsistent {
        chemical_potentials_mu: Vec<String>,
        internal_irrev_count: usize,
        exchange_irrev_skipped: usize,
    },
    /// 2nd Law VIOLATED (Futile Cycle / Perpetual Motion): exact integer flux vector
    /// `v ∈ ℤ^r_{≥0} \ {0}` satisfies `N_internal · v = 0`.
    FutileCycleDetected {
        flux_counterexample_v: Vec<String>,
        involved_reaction_indices: Vec<usize>,
        involved_reaction_ids: Vec<String>,
        internal_irrev_count: usize,
        exchange_irrev_skipped: usize,
    },
}

/// High-level model 2nd-Law audit with strict internal vs. exchange partitioning.
pub fn audit_model_second_law(model: &ScientificModel) -> FarkasThermoVerdict {
    let dyn_species: Vec<String> = model
        .species
        .iter()
        .filter(|s| s.role == SpeciesRole::Dynamic && !s.is_empty_set_placeholder())
        .map(|s| s.id.clone())
        .collect();
    let dyn_set: BTreeSet<&str> = dyn_species.iter().map(|s| s.as_str()).collect();
    let idx_map: BTreeMap<&str, usize> = dyn_species
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let n = dyn_species.len();
    let mut internal_sparse_cols: Vec<Vec<(usize, BigRational)>> = Vec::new();
    let mut internal_rxn_ids: Vec<String> = Vec::new();
    let mut exchange_skipped = 0usize;

    for rxn in &model.reactions {
        if rxn.reversible {
            continue;
        }
        if !rxn.is_closed_internal(&dyn_set) {
            exchange_skipped += 1;
            continue;
        }
        let mut col_map: BTreeMap<usize, BigRational> = BTreeMap::new();
        for r in &rxn.reactants {
            if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                *col_map.entry(i).or_insert_with(BigRational::zero) -= &r.stoichiometry;
            }
        }
        for p in &rxn.products {
            if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                *col_map.entry(i).or_insert_with(BigRational::zero) += &p.stoichiometry;
            }
        }
        let col: Vec<(usize, BigRational)> =
            col_map.into_iter().filter(|(_, q)| !q.is_zero()).collect();
        if col.is_empty() {
            // Pure catalytic null column (E -> E) is skipped rather than treated as perpetual motion
            exchange_skipped += 1;
            continue;
        }
        internal_sparse_cols.push(col);
        internal_rxn_ids.push(rxn.id.clone());
    }

    let r = internal_sparse_cols.len();
    match decide_second_law_sparse(n, &internal_sparse_cols) {
        FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu,
            ..
        } => FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu,
            internal_irrev_count: r,
            exchange_irrev_skipped: exchange_skipped,
        },
        FarkasThermoVerdict::FutileCycleDetected {
            flux_counterexample_v,
            involved_reaction_indices,
            ..
        } => {
            let ids = involved_reaction_indices
                .iter()
                .filter_map(|&idx| internal_rxn_ids.get(idx).cloned())
                .collect();
            FarkasThermoVerdict::FutileCycleDetected {
                flux_counterexample_v,
                involved_reaction_indices,
                involved_reaction_ids: ids,
                internal_irrev_count: r,
                exchange_irrev_skipped: exchange_skipped,
            }
        }
    }
}

/// Exact Farkas dichotomy over `ℚ` via Phase-I Simplex with Bland's anti-cycling rule.
/// `n_irrev` has shape `n_species × n_irrev_rxns`.
pub fn decide_second_law_exact(n_irrev: &[Vec<BigRational>]) -> FarkasThermoVerdict {
    let n = n_irrev.len();
    let r = if n > 0 { n_irrev[0].len() } else { 0 };
    if r == 0 || n == 0 {
        return FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu: vec!["0".to_string(); n],
            internal_irrev_count: r,
            exchange_irrev_skipped: 0,
        };
    }
    let mut sparse_cols: Vec<Vec<(usize, BigRational)>> = vec![Vec::new(); r];
    for (i, row) in n_irrev.iter().enumerate() {
        for (j, val) in row.iter().enumerate() {
            if !val.is_zero() {
                sparse_cols[j].push((i, val.clone()));
            }
        }
    }
    decide_second_law_sparse(n, &sparse_cols)
}

/// Sparse exact Farkas dichotomy over `ℚ` with zero dense `n × r` pre-allocation,
/// O(nnz) antiparallel cycle short-circuit, O(nnz) adjacency-list dead-end peeling,
/// and compacted Phase-I Bland Simplex restricted strictly to the unpeeled core.
pub fn decide_second_law_sparse(
    n: usize,
    sparse_cols_in: &[Vec<(usize, BigRational)>],
) -> FarkasThermoVerdict {
    let r = sparse_cols_in.len();
    if r == 0 || n == 0 {
        return FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu: vec!["0".to_string(); n],
            internal_irrev_count: r,
            exchange_irrev_skipped: 0,
        };
    }

    // Canonicalize columns (merge duplicates, sort by species index, drop zeros) so public API
    // callers passing unsorted entries or leading zeros can never divide by zero or miss pairs.
    let sparse_cols: Vec<Vec<(usize, BigRational)>> = sparse_cols_in
        .iter()
        .map(|col| {
            let mut m: BTreeMap<usize, BigRational> = BTreeMap::new();
            for (s, q) in col {
                if *s < n && !q.is_zero() {
                    *m.entry(*s).or_insert_with(BigRational::zero) += q;
                }
            }
            m.into_iter().filter(|(_, q)| !q.is_zero()).collect()
        })
        .collect();
    let sparse_cols = &sparse_cols;

    // 1. O(nnz) Antiparallel 2-reaction futile-cycle short-circuit
    let mut norm_map: BTreeMap<Vec<(usize, BigRational)>, (usize, BigRational)> = BTreeMap::new();
    for (j, col) in sparse_cols.iter().enumerate() {
        let Some((_, first_val)) = col.first() else {
            continue;
        };
        let scale = first_val.abs();
        let norm_pos: Vec<(usize, BigRational)> =
            col.iter().map(|(i, v)| (*i, v / &scale)).collect();
        let norm_neg: Vec<(usize, BigRational)> = norm_pos.iter().map(|(i, v)| (*i, -v)).collect();
        if let Some((i_match, scale_i)) = norm_map.get(&norm_neg) {
            let lcm_d = scale.denom().lcm(scale_i.denom());
            let vi = (scale.numer() * (&lcm_d / scale.denom())).abs();
            let vj = (scale_i.numer() * (&lcm_d / scale_i.denom())).abs();
            let g = vi.gcd(&vj);
            let vi = if g > BigInt::one() { vi / &g } else { vi };
            let vj = if g > BigInt::one() { vj / &g } else { vj };
            let mut flux_v = vec!["0".to_string(); r];
            flux_v[*i_match] = vi.to_string();
            flux_v[j] = vj.to_string();
            return FarkasThermoVerdict::FutileCycleDetected {
                flux_counterexample_v: flux_v,
                involved_reaction_indices: vec![*i_match, j],
                involved_reaction_ids: Vec::new(),
                internal_irrev_count: r,
                exchange_irrev_skipped: 0,
            };
        }
        norm_map.entry(norm_pos).or_insert((j, scale));
    }

    // 2. O(nnz) Queue-driven topological dead-end peeling via sparse species adjacency lists
    let mut sp_adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n]; // (rxn_idx, is_pos)
    let mut pos_deg = vec![0usize; n];
    let mut neg_deg = vec![0usize; n];
    for (j, col) in sparse_cols.iter().enumerate() {
        for &(s, ref q) in col {
            if q.is_positive() {
                sp_adj[s].push((j, true));
                pos_deg[s] += 1;
            } else if q.is_negative() {
                sp_adj[s].push((j, false));
                neg_deg[s] += 1;
            }
        }
    }

    let mut active_rxn = vec![true; r];
    let mut active_sp = vec![true; n];
    // Each entry: (peeled_species, only_produced, reactions_peeled_at_this_step)
    let mut peel_order: Vec<(usize, bool, Vec<usize>)> = Vec::new();
    // Use FIFO VecDeque (BFS layer-by-layer peeling) so reverse potential depth is minimized!
    let mut queue: VecDeque<usize> = (0..n)
        .filter(|&s| (pos_deg[s] > 0) != (neg_deg[s] > 0))
        .collect();
    for s in 0..n {
        if pos_deg[s] == 0 && neg_deg[s] == 0 {
            active_sp[s] = false;
        }
    }

    while let Some(s) = queue.pop_front() {
        if !active_sp[s] {
            continue;
        }
        let has_pos = pos_deg[s] > 0;
        let has_neg = neg_deg[s] > 0;
        if !has_pos && !has_neg {
            active_sp[s] = false;
            continue;
        }
        if has_pos == has_neg {
            continue;
        }
        active_sp[s] = false;
        let mut peeled_rxns = Vec::new();
        for &(j, _) in &sp_adj[s] {
            if !active_rxn[j] {
                continue;
            }
            active_rxn[j] = false;
            peeled_rxns.push(j);
            for &(other_s, ref q) in &sparse_cols[j] {
                if q.is_positive() {
                    pos_deg[other_s] = pos_deg[other_s].saturating_sub(1);
                } else if q.is_negative() {
                    neg_deg[other_s] = neg_deg[other_s].saturating_sub(1);
                }
                if active_sp[other_s] && ((pos_deg[other_s] > 0) != (neg_deg[other_s] > 0)) {
                    queue.push_back(other_s);
                }
            }
        }
        if !peeled_rxns.is_empty() {
            peel_order.push((s, has_pos, peeled_rxns));
        }
    }

    // Scale columns to integers once for exact potential lifting & verification
    let mut col_ints: Vec<Vec<(usize, BigInt)>> = Vec::with_capacity(r);
    for col in sparse_cols {
        let mut lcm_d = BigInt::one();
        for (_, q) in col {
            lcm_d = lcm_d.lcm(q.denom());
        }
        col_ints.push(
            col.iter()
                .map(|(i, q)| (*i, q.numer() * (&lcm_d / q.denom())))
                .collect(),
        );
    }

    // Helper: inductively lift chemical potentials through reverse peeling order.
    // Every non-peeled species (core species + zero-degree endpoints) starts assigned (0 or core_mu).
    // At each step `(s, only_produced, peeled_rxns)`, setting `mu[s] = ±req` yields
    // `mu[s] * nu[s, j] + rest_dot = rest_dot - req * |nu[s, j]| < 0` iff `req * |nu[s, j]| > rest_dot`.
    // Using tight `rest_dot / |nu_s| + 1` (only when `rest_dot >= 0`) keeps potentials linear instead of exponential!
    let lift_peeled_mu = |base_mu: &mut [BigInt]| -> bool {
        for (s, only_produced, peeled_rxns) in peel_order.iter().rev() {
            let mut req = BigInt::zero();
            for &j in peeled_rxns {
                let col = &col_ints[j];
                let mut nu_s = BigInt::zero();
                let mut rest_dot = BigInt::zero();
                for (sp_i, nu) in col {
                    if *sp_i == *s {
                        nu_s = nu.clone();
                    } else {
                        rest_dot += &base_mu[*sp_i] * nu;
                    }
                }
                if !nu_s.is_zero() && !rest_dot.is_negative() {
                    let needed = (&rest_dot / nu_s.abs()) + BigInt::one();
                    if needed > req {
                        req = needed;
                    }
                }
            }
            base_mu[*s] = if *only_produced { -req } else { req };
        }
        col_ints.iter().all(|col| {
            let dot: BigInt = col.iter().map(|(i, nu)| &base_mu[*i] * nu).sum();
            dot.is_negative()
        })
    };

    let rem_rxns: Vec<usize> = (0..r).filter(|&j| active_rxn[j]).collect();
    if rem_rxns.is_empty() {
        let mut mu = vec![BigInt::zero(); n];
        if lift_peeled_mu(&mut mu) {
            return FarkasThermoVerdict::ThermodynamicallyConsistent {
                chemical_potentials_mu: mu.into_iter().map(|v| v.to_string()).collect(),
                internal_irrev_count: r,
                exchange_irrev_skipped: 0,
            };
        }
    }

    // 3. Compact Phase-I Simplex onto ONLY the unpeeled core `(rem_sp, rem_rxns)`!
    let mut rem_sp_set: BTreeSet<usize> = BTreeSet::new();
    for &j in &rem_rxns {
        for &(s, _) in &sparse_cols[j] {
            rem_sp_set.insert(s);
        }
    }
    let rem_sp: Vec<usize> = rem_sp_set.into_iter().collect();
    let sp_to_sub: HashMap<usize, usize> = rem_sp
        .iter()
        .enumerate()
        .map(|(sub, &orig)| (orig, sub))
        .collect();

    let n_sub = rem_sp.len();
    let r_sub = rem_rxns.len();

    let col_a0 = r_sub;
    let col_ap_start = r_sub + 1;
    let col_am_start = r_sub + 1 + n_sub;
    let total_vars = r_sub + 1 + 2 * n_sub;
    let rhs_col = total_vars;
    let m = n_sub + 1;

    let zero = BigRational::zero();
    let one = BigRational::one();
    let mut tab = vec![vec![zero.clone(); total_vars + 1]; m + 1];

    // Row 0: ∑ v_j + a_0 = 1
    for cell in tab[0].iter_mut().take(r_sub) {
        *cell = one.clone();
    }
    tab[0][col_a0] = one.clone();
    tab[0][rhs_col] = one.clone();

    // Rows 1..n_sub: N_sub[i][j] v_j + a_i^+ - a_i^- = 0
    for (sub_j, &orig_j) in rem_rxns.iter().enumerate() {
        for &(orig_s, ref q) in &sparse_cols[orig_j] {
            if let Some(&sub_s) = sp_to_sub.get(&orig_s) {
                tab[sub_s + 1][sub_j] = q.clone();
            }
        }
    }
    for i in 0..n_sub {
        tab[i + 1][col_ap_start + i] = one.clone();
        tab[i + 1][col_am_start + i] = -one.clone();
    }

    // Objective row m: minimize a_0 + ∑ (a_i^+ + a_i^-), reduced against initial basis
    tab[m][col_a0] = one.clone();
    for i in 0..n_sub {
        tab[m][col_ap_start + i] = one.clone();
        tab[m][col_am_start + i] = one.clone();
    }
    for row in 0..m {
        let src_row = tab[row].clone();
        for (dst, src) in tab[m].iter_mut().zip(src_row.iter()).take(rhs_col + 1) {
            *dst -= src;
        }
    }

    let mut basis: Vec<usize> = Vec::with_capacity(m);
    basis.push(col_a0);
    for i in 0..n_sub {
        basis.push(col_ap_start + i);
    }

    // Bland's Rule Simplex loop (guaranteed finite termination, zero cycling)
    loop {
        let entering = (0..total_vars).find(|&j| tab[m][j].is_negative());
        let Some(enter_col) = entering else {
            break;
        };
        let mut leaving: Option<(usize, BigRational, usize)> = None;
        for (row, &bvar) in basis.iter().enumerate() {
            if tab[row][enter_col].is_positive() {
                let ratio = &tab[row][rhs_col] / &tab[row][enter_col];
                let replace = match &leaving {
                    None => true,
                    Some((_, best_r, best_bvar)) => {
                        ratio < *best_r || (ratio == *best_r && bvar < *best_bvar)
                    }
                };
                if replace {
                    leaving = Some((row, ratio, bvar));
                }
            }
        }
        let (leave_row, _, _) = leaving.expect("Phase-I LP is bounded below by 0");
        let piv = tab[leave_row][enter_col].clone();
        for cell in tab[leave_row].iter_mut().take(rhs_col + 1) {
            *cell = &*cell / &piv;
        }
        let piv_row = tab[leave_row].clone();
        for (row_idx, row_slice) in tab.iter_mut().enumerate().take(m + 1) {
            if row_idx != leave_row && !row_slice[enter_col].is_zero() {
                let factor = row_slice[enter_col].clone();
                for (cell, piv_cell) in row_slice.iter_mut().zip(piv_row.iter()).take(rhs_col + 1) {
                    *cell -= &factor * piv_cell;
                }
            }
        }
        basis[leave_row] = enter_col;
    }

    let opt_z = -&tab[m][rhs_col];
    if opt_z.is_zero() {
        let mut v_q = vec![zero.clone(); r];
        for (row, &bvar) in basis.iter().enumerate() {
            if bvar < r_sub {
                v_q[rem_rxns[bvar]] = tab[row][rhs_col].clone();
            }
        }
        let v_int = scale_q_to_primitive_int(&v_q);
        debug_assert!(
            v_int.iter().all(|x| !x.is_negative()) && v_int.iter().any(|x| x.is_positive())
        );
        let involved: Vec<usize> = v_int
            .iter()
            .enumerate()
            .filter(|(_, x)| x.is_positive())
            .map(|(j, _)| j)
            .collect();
        FarkasThermoVerdict::FutileCycleDetected {
            flux_counterexample_v: v_int.into_iter().map(|x| x.to_string()).collect(),
            involved_reaction_indices: involved,
            involved_reaction_ids: Vec::new(),
            internal_irrev_count: r,
            exchange_irrev_skipped: 0,
        }
    } else {
        // Dual chemical potential y_i = 1 - r_{a_i^+} on unpeeled core satisfies y^T N_sub < 0
        let mut y_q = Vec::with_capacity(n_sub);
        for i in 0..n_sub {
            y_q.push(&one - &tab[m][col_ap_start + i]);
        }
        let core_mu = scale_q_to_primitive_int(&y_q);
        let mut mu_int = vec![BigInt::zero(); n];
        for (&orig_s, val) in rem_sp.iter().zip(core_mu) {
            mu_int[orig_s] = val;
        }
        let ok = lift_peeled_mu(&mut mu_int);
        assert!(ok, "Farkas dual invariant violated after peeled lifting");
        FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu: mu_int.into_iter().map(|x| x.to_string()).collect(),
            internal_irrev_count: r,
            exchange_irrev_skipped: 0,
        }
    }
}

fn scale_q_to_primitive_int(v: &[BigRational]) -> Vec<BigInt> {
    let mut lcm_den = BigInt::one();
    for q in v {
        lcm_den = lcm_den.lcm(q.denom());
    }
    let scale = BigRational::from_integer(lcm_den);
    let mut ints: Vec<BigInt> = v.iter().map(|q| (q * &scale).to_integer()).collect();
    let mut g = BigInt::zero();
    for x in &ints {
        g = g.gcd(&x.abs());
    }
    if !g.is_zero() && !g.is_one() {
        for x in &mut ints {
            *x = &*x / &g;
        }
    }
    ints
}

/// Structured Wegscheider detailed-balance summary for closed internal reversible cycles.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WegscheiderAuditSummary {
    pub internal_reversible_reactions: usize,
    pub keq_extracted_reactions: usize,
    pub closed_reversible_cycles: usize,
    pub violations: Vec<WegscheiderViolation>,
}

fn contains_any_species(expr: &MathExpr, dyn_set: &BTreeSet<&str>) -> bool {
    match expr {
        MathExpr::Var(s) => dyn_set.contains(s.as_str()),
        MathExpr::Const(_) | MathExpr::Unknown(_) => false,
        MathExpr::Neg(a) | MathExpr::Exp(a) | MathExpr::Ln(a) => contains_any_species(a, dyn_set),
        MathExpr::Sub(a, b) | MathExpr::Div(a, b) | MathExpr::Pow(a, b) => {
            contains_any_species(a, dyn_set) || contains_any_species(b, dyn_set)
        }
        MathExpr::Add(xs) | MathExpr::Mul(xs) => {
            xs.iter().any(|x| contains_any_species(x, dyn_set))
        }
    }
}

/// Parse a pure mass-action monomial `k * ∏ S_i^{e_i}`, returning `(rate_const, species_exponents)`.
/// Returns `None` if the expression is not a pure multiplicative mass-action term (zero false positives).
fn parse_mass_action_monomial(
    expr: &MathExpr,
    dyn_set: &BTreeSet<&str>,
    params: &BTreeMap<String, f64>,
) -> Option<(f64, BTreeMap<String, u32>)> {
    match expr {
        MathExpr::Const(v) => {
            if v.is_finite() && *v > 0.0 {
                Some((*v, BTreeMap::new()))
            } else {
                None
            }
        }
        MathExpr::Var(s) => {
            if dyn_set.contains(s.as_str()) {
                let mut m = BTreeMap::new();
                m.insert(s.clone(), 1);
                Some((1.0, m))
            } else if let Some(&val) = params.get(s) {
                if val.is_finite() && val > 0.0 {
                    Some((val, BTreeMap::new()))
                } else {
                    None
                }
            } else {
                None
            }
        }
        MathExpr::Pow(base, exp) => {
            let MathExpr::Const(ev) = **exp else {
                return None;
            };
            let ei = ev.round() as u32;
            let ei_i32 = i32::try_from(ei).ok()?;
            if (ev - ei as f64).abs() > 1e-9 || ei == 0 {
                return None;
            }
            let (k, mut m) = parse_mass_action_monomial(base, dyn_set, params)?;
            for v in m.values_mut() {
                *v = v.saturating_mul(ei);
            }
            let kp = k.powi(ei_i32);
            if kp.is_finite() && kp > 0.0 {
                Some((kp, m))
            } else {
                None
            }
        }
        MathExpr::Mul(factors) => {
            let mut k_acc = 1.0f64;
            let mut m_acc: BTreeMap<String, u32> = BTreeMap::new();
            for f in factors {
                let (kf, mf) = parse_mass_action_monomial(f, dyn_set, params)?;
                k_acc *= kf;
                for (sp, e) in mf {
                    *m_acc.entry(sp).or_insert(0) += e;
                }
            }
            if k_acc.is_finite() && k_acc > 0.0 {
                Some((k_acc, m_acc))
            } else {
                None
            }
        }
        MathExpr::Div(num, den) => {
            if contains_any_species(den, dyn_set) {
                return None;
            }
            let (kn, mn) = parse_mass_action_monomial(num, dyn_set, params)?;
            let (kd, md) = parse_mass_action_monomial(den, dyn_set, params)?;
            if !md.is_empty() || kd <= 0.0 {
                return None;
            }
            Some((kn / kd, mn))
        }
        _ => None,
    }
}

/// Extract exact mass-action equilibrium constant `K_eq = k_f / k_r` from a closed internal
/// reversible reaction's MathML kinetic law (zero-false-positive: returns `None` for non-mass-action).
pub fn extract_mass_action_keq(
    rxn: &Reaction,
    dyn_set: &BTreeSet<&str>,
    global_params: &BTreeMap<String, f64>,
) -> Option<f64> {
    let law = rxn.kinetic_law.as_ref()?;
    let mut params = global_params.clone();
    for (k, v) in &rxn.local_parameters {
        params.insert(k.clone(), *v);
    }

    fn peel_diff<'a>(
        e: &'a MathExpr,
        dyn_set: &BTreeSet<&str>,
    ) -> Option<(&'a MathExpr, &'a MathExpr)> {
        match e {
            MathExpr::Sub(a, b) => Some((a.as_ref(), b.as_ref())),
            MathExpr::Add(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
                (a, MathExpr::Neg(b)) => Some((a, b.as_ref())),
                (MathExpr::Neg(b), a) => Some((a, b.as_ref())),
                _ => None,
            },
            MathExpr::Mul(factors) => {
                let mut diff_found = None;
                for f in factors {
                    if let Some(pair) = peel_diff(f, dyn_set) {
                        if diff_found.is_some() {
                            return None;
                        }
                        diff_found = Some(pair);
                    } else if contains_any_species(f, dyn_set) {
                        return None;
                    }
                }
                diff_found
            }
            _ => None,
        }
    }

    let (fwd, rev) = peel_diff(law, dyn_set)?;
    let (kf, fwd_sp) = parse_mass_action_monomial(fwd, dyn_set, &params)?;
    let (kr, rev_sp) = parse_mass_action_monomial(rev, dyn_set, &params)?;

    let mut exp_r: BTreeMap<String, u32> = BTreeMap::new();
    for t in &rxn.reactants {
        if !t.stoichiometry.is_integer() || !t.stoichiometry.is_positive() {
            return None;
        }
        let s: u32 = t.stoichiometry.numer().try_into().ok()?;
        *exp_r.entry(t.species_id.clone()).or_insert(0) += s;
    }
    let mut exp_p: BTreeMap<String, u32> = BTreeMap::new();
    for t in &rxn.products {
        if !t.stoichiometry.is_integer() || !t.stoichiometry.is_positive() {
            return None;
        }
        let s: u32 = t.stoichiometry.numer().try_into().ok()?;
        *exp_p.entry(t.species_id.clone()).or_insert(0) += s;
    }

    if fwd_sp == exp_r && rev_sp == exp_p && kf > 0.0 && kr > 0.0 {
        Some(kf / kr)
    } else {
        None
    }
}

/// Audit Wegscheider detailed-balance conditions `∏_j K_{eq,j}^{w_j} = 1` across ALL
/// closed internal reversible mass-action cycles of a `ScientificModel`.
pub fn audit_model_wegscheider(model: &ScientificModel) -> WegscheiderAuditSummary {
    let dyn_species: Vec<String> = model
        .species
        .iter()
        .filter(|s| s.role == SpeciesRole::Dynamic && !s.is_empty_set_placeholder())
        .map(|s| s.id.clone())
        .collect();
    let dyn_set: BTreeSet<&str> = dyn_species.iter().map(|s| s.as_str()).collect();
    let idx_map: BTreeMap<&str, usize> = dyn_species
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    // Exclude global parameters dynamically mutated by assignmentRule / rateRule so stale
    // initial parameter values never trigger false Wegscheider violations.
    let ruled_vars: BTreeSet<&str> = model.rules.iter().map(|r| r.variable.as_str()).collect();
    let mut static_global_params = model.global_parameters.clone();
    static_global_params.retain(|k, _| !ruled_vars.contains(k.as_str()));

    let species_map: HashMap<&str, &Species> =
        model.species.iter().map(|s| (s.id.as_str(), s)).collect();

    let mut rev_ids = Vec::new();
    let mut keqs = Vec::new();
    let mut rows_by_species: Vec<Vec<(usize, BigInt)>> = vec![Vec::new(); dyn_species.len()];

    for rxn in &model.reactions {
        if !rxn.reversible || !rxn.is_closed_internal(&dyn_set) {
            continue;
        }
        // Zero-false-positive multi-compartment guard: if reactants and products span compartments
        // with DIFFERENT volumes or units, or non-constant volumes, exclude cross-volume transport
        // steps from pure single-compartment Wegscheider cycles.
        let mut comp_vols: Vec<&BigRational> = Vec::new();
        let mut comp_units: Vec<&Option<String>> = Vec::new();
        let mut has_var_comp = false;
        for t in rxn.reactants.iter().chain(rxn.products.iter()) {
            if let Some(sp) = species_map.get(t.species_id.as_str()) {
                if let Some(c) = model.compartments.get(&sp.compartment) {
                    if !c.constant {
                        has_var_comp = true;
                    }
                    comp_vols.push(&c.size);
                    comp_units.push(&c.units);
                }
            }
        }
        if comp_vols.windows(2).any(|w| w[0] != w[1]) {
            continue;
        }
        if has_var_comp || comp_units.windows(2).any(|w| w[0] != w[1]) {
            continue;
        }
        let mut net: BTreeMap<usize, BigRational> = BTreeMap::new();
        for r in &rxn.reactants {
            if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                *net.entry(i).or_insert_with(BigRational::zero) -= &r.stoichiometry;
            }
        }
        for p in &rxn.products {
            if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                *net.entry(i).or_insert_with(BigRational::zero) += &p.stoichiometry;
            }
        }
        let mut lcm_d = BigInt::one();
        for q in net.values() {
            lcm_d = lcm_d.lcm(q.denom());
        }
        let col_idx = rev_ids.len();
        for (s_idx, q) in net {
            if !q.is_zero() {
                let v = q.numer() * (&lcm_d / q.denom());
                rows_by_species[s_idx].push((col_idx, v));
            }
        }
        let keq = extract_mass_action_keq(rxn, &dyn_set, &static_global_params);
        rev_ids.push(rxn.id.clone());
        keqs.push(keq);
    }

    let n_rev = rev_ids.len();
    let keq_extracted = keqs.iter().filter(|k| k.is_some()).count();
    let cycles = if n_rev > 0 {
        sparse_exact_right_nullspace(n_rev, &rows_by_species)
    } else {
        Vec::new()
    };
    let closed_cycles = cycles.len();
    let violations = if !cycles.is_empty() {
        audit_wegscheider_from_cycles(&rev_ids, &cycles, &keqs, 1e-4)
    } else {
        Vec::new()
    };

    WegscheiderAuditSummary {
        internal_reversible_reactions: n_rev,
        keq_extracted_reactions: keq_extracted,
        closed_reversible_cycles: closed_cycles,
        violations,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn farkas_detects_futile_cycle_and_certifies_acyclic_cascade() {
        let q = |x: i64| BigRational::from_integer(BigInt::from(x));
        // Futile cycle: A -> B, B -> C, C -> A (3 species, 3 irrev reactions)
        let cycle = vec![
            vec![q(-1), q(0), q(1)],
            vec![q(1), q(-1), q(0)],
            vec![q(0), q(1), q(-1)],
        ];
        match decide_second_law_exact(&cycle) {
            FarkasThermoVerdict::FutileCycleDetected {
                flux_counterexample_v,
                ..
            } => assert_eq!(flux_counterexample_v, vec!["1", "1", "1"]),
            other => panic!("Expected futile cycle, got {:?}", other),
        }

        // Acyclic cascade: A -> B -> C (strictly decreasing chemical potential μ_A > μ_B > μ_C)
        let cascade = vec![vec![q(-1), q(0)], vec![q(1), q(-1)], vec![q(0), q(1)]];
        match decide_second_law_exact(&cascade) {
            FarkasThermoVerdict::ThermodynamicallyConsistent {
                chemical_potentials_mu,
                ..
            } => {
                let mu: Vec<i64> = chemical_potentials_mu
                    .iter()
                    .map(|s| s.parse().unwrap())
                    .collect();
                assert!(mu[1] - mu[0] < 0);
                assert!(mu[2] - mu[1] < 0);
            }
            other => panic!("Expected thermodynamic consistency, got {:?}", other),
        }
    }

    #[test]
    fn open_system_exchange_reactions_do_not_trigger_false_perpetual_motion() {
        use organon_ir::{Compartment, Reaction, Species, SpeciesRole, StoichTerm};
        let mut compartments = BTreeMap::new();
        compartments.insert(
            "cell".into(),
            Compartment {
                id: "cell".into(),
                size: BigRational::from_integer(1.into()),
                constant: true,
                units: None,
            },
        );
        // Open system: inflow ∅ -> X and outflow X -> ∅ (exchange reactions, NOT a closed futile cycle!)
        let model = ScientificModel {
            id: "open_inflow_outflow".into(),
            name: None,
            compartments,
            global_parameters: BTreeMap::new(),
            global_parameter_units: BTreeMap::new(),
            unit_definitions: BTreeMap::new(),
            species: vec![Species {
                id: "X".into(),
                name: None,
                compartment: "cell".into(),
                role: SpeciesRole::Dynamic,
                has_only_substance_units: false,
                initial_value: None,
                substance_units: None,
                sbo_term: None,
            }],
            reactions: vec![
                Reaction {
                    id: "inflow".into(),
                    reversible: false,
                    reactants: vec![],
                    products: vec![StoichTerm {
                        species_id: "X".into(),
                        stoichiometry: BigRational::from_integer(1.into()),
                    }],
                    kinetic_law: None,
                    local_parameters: BTreeMap::new(),
                    local_parameter_units: BTreeMap::new(),
                },
                Reaction {
                    id: "outflow".into(),
                    reversible: false,
                    reactants: vec![StoichTerm {
                        species_id: "X".into(),
                        stoichiometry: BigRational::from_integer(1.into()),
                    }],
                    products: vec![],
                    kinetic_law: None,
                    local_parameters: BTreeMap::new(),
                    local_parameter_units: BTreeMap::new(),
                },
            ],
            rules: vec![],
            has_rules: false,
            has_events: false,
            has_delays: false,
            has_stoichiometry_math: false,
            non_integer_stoich_warnings: vec![],
            function_definitions_inlined: 0,
        };
        match audit_model_second_law(&model) {
            FarkasThermoVerdict::ThermodynamicallyConsistent {
                internal_irrev_count,
                exchange_irrev_skipped,
                ..
            } => {
                assert_eq!(internal_irrev_count, 0);
                assert_eq!(exchange_irrev_skipped, 2);
            }
            other => panic!("Open system falsely flagged as futile cycle: {:?}", other),
        }
    }

    #[test]
    fn wegscheider_model_audit_detects_inconsistent_mass_action_cycle_and_clears_balanced() {
        use organon_ir::{Compartment, Species, StoichTerm};
        let mk_rxn = |id: &str, r: &str, p: &str, kf: f64, kr: f64| Reaction {
            id: id.into(),
            reversible: true,
            reactants: vec![StoichTerm {
                species_id: r.into(),
                stoichiometry: BigRational::from_integer(1.into()),
            }],
            products: vec![StoichTerm {
                species_id: p.into(),
                stoichiometry: BigRational::from_integer(1.into()),
            }],
            kinetic_law: Some(MathExpr::Sub(
                Box::new(MathExpr::Mul(vec![
                    MathExpr::Const(kf),
                    MathExpr::Var(r.into()),
                ])),
                Box::new(MathExpr::Mul(vec![
                    MathExpr::Const(kr),
                    MathExpr::Var(p.into()),
                ])),
            )),
            local_parameters: BTreeMap::new(),
            local_parameter_units: BTreeMap::new(),
        };
        let mk_model = |k3_f: f64, k3_r: f64| {
            let mut compartments = BTreeMap::new();
            compartments.insert(
                "cell".into(),
                Compartment {
                    id: "cell".into(),
                    size: BigRational::from_integer(1.into()),
                    constant: true,
                    units: None,
                },
            );
            ScientificModel {
                id: "triangle".into(),
                name: None,
                compartments,
                global_parameters: BTreeMap::new(),
                global_parameter_units: BTreeMap::new(),
                unit_definitions: BTreeMap::new(),
                species: ["A", "B", "C"]
                    .iter()
                    .map(|s| Species {
                        id: (*s).into(),
                        name: None,
                        compartment: "cell".into(),
                        role: SpeciesRole::Dynamic,
                        has_only_substance_units: false,
                        initial_value: None,
                        substance_units: None,
                        sbo_term: None,
                    })
                    .collect(),
                reactions: vec![
                    mk_rxn("R1", "A", "B", 4.0, 2.0), // K1 = 2
                    mk_rxn("R2", "B", "C", 6.0, 2.0), // K2 = 3
                    mk_rxn("R3", "C", "A", k3_f, k3_r),
                ],
                rules: vec![],
                has_rules: false,
                has_events: false,
                has_delays: false,
                has_stoichiometry_math: false,
                non_integer_stoich_warnings: vec![],
                function_definitions_inlined: 0,
            }
        };

        // Broken cycle: K1*K2*K3 = 2 * 3 * 5 = 30 != 1
        let broken = audit_model_wegscheider(&mk_model(5.0, 1.0));
        assert_eq!(broken.closed_reversible_cycles, 1);
        assert_eq!(broken.keq_extracted_reactions, 3);
        assert_eq!(broken.violations.len(), 1);

        // Balanced cycle: K1*K2*K3 = 2 * 3 * (1/6) = 1
        let balanced = audit_model_wegscheider(&mk_model(1.0, 6.0));
        assert_eq!(balanced.closed_reversible_cycles, 1);
        assert!(balanced.violations.is_empty());

        // Multi-compartment unequal-volume transport cycle MUST NOT trigger false Wegscheider violation
        let mut multi = mk_model(5.0, 1.0);
        multi.compartments.insert(
            "nucleus".into(),
            Compartment {
                id: "nucleus".into(),
                size: BigRational::new(BigInt::from(1), BigInt::from(5)),
                constant: true,
                units: None,
            },
        );
        multi.species[1].compartment = "nucleus".into();
        let multi_res = audit_model_wegscheider(&multi);
        assert!(
            multi_res.violations.is_empty(),
            "Unequal-volume multi-compartment transport must not be flagged as single-compartment Wegscheider violation"
        );
    }
}
