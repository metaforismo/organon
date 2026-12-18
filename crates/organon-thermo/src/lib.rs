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
use organon_ir::{ScientificModel, SpeciesRole};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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
        .filter(|s| s.role == SpeciesRole::Dynamic)
        .map(|s| s.id.clone())
        .collect();
    let dyn_set: BTreeSet<&str> = dyn_species.iter().map(|s| s.as_str()).collect();
    let idx_map: BTreeMap<&str, usize> = dyn_species
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let n = dyn_species.len();
    let mut internal_cols: Vec<Vec<BigRational>> = Vec::new();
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
        let mut col = vec![BigRational::zero(); n];
        for r in &rxn.reactants {
            if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                col[i] -= &r.stoichiometry;
            }
        }
        for p in &rxn.products {
            if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                col[i] += &p.stoichiometry;
            }
        }
        if col.iter().all(|q| q.is_zero()) {
            // Pure catalytic null column (E -> E) is skipped rather than treated as perpetual motion
            exchange_skipped += 1;
            continue;
        }
        internal_cols.push(col);
        internal_rxn_ids.push(rxn.id.clone());
    }

    let r = internal_cols.len();
    let mut n_irrev = vec![vec![BigRational::zero(); r]; n];
    for (j, col) in internal_cols.iter().enumerate() {
        for i in 0..n {
            n_irrev[i][j] = col[i].clone();
        }
    }

    match decide_second_law_exact(&n_irrev) {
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

    // Phase-I LP variables:
    //   [0 .. r)           : v_0 .. v_{r-1}   (cost 0)
    //   [r]                : a_0              (cost 1, initial basis row 0)
    //   [r+1 .. r+1+n)     : a_1^+ .. a_n^+   (cost 1, initial basis rows 1..n)
    //   [r+1+n .. r+1+2n)  : a_1^- .. a_n^-   (cost 1)
    let col_a0 = r;
    let col_ap_start = r + 1;
    let col_am_start = r + 1 + n;
    let total_vars = r + 1 + 2 * n;
    let rhs_col = total_vars;
    let m = n + 1;

    let zero = BigRational::zero();
    let one = BigRational::one();
    let mut tab = vec![vec![zero.clone(); total_vars + 1]; m + 1];

    // Row 0: ∑ v_j + a_0 = 1
    for cell in tab[0].iter_mut().take(r) {
        *cell = one.clone();
    }
    tab[0][col_a0] = one.clone();
    tab[0][rhs_col] = one.clone();

    // Rows 1..n: N[i][j] v_j + a_i^+ - a_i^- = 0
    for i in 0..n {
        for j in 0..r {
            tab[i + 1][j] = n_irrev[i][j].clone();
        }
        tab[i + 1][col_ap_start + i] = one.clone();
        tab[i + 1][col_am_start + i] = -one.clone();
    }

    // Objective row m: minimize a_0 + ∑ (a_i^+ + a_i^-), reduced against initial basis
    tab[m][col_a0] = one.clone();
    for i in 0..n {
        tab[m][col_ap_start + i] = one.clone();
        tab[m][col_am_start + i] = one.clone();
    }
    for row in 0..m {
        for c in 0..=rhs_col {
            let sub = tab[row][c].clone();
            tab[m][c] -= sub;
        }
    }

    let mut basis: Vec<usize> = Vec::with_capacity(m);
    basis.push(col_a0);
    for i in 0..n {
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
        for row in 0..=m {
            if row != leave_row && !tab[row][enter_col].is_zero() {
                let factor = tab[row][enter_col].clone();
                for c in 0..=rhs_col {
                    let sub = &factor * &tab[leave_row][c];
                    tab[row][c] -= sub;
                }
            }
        }
        basis[leave_row] = enter_col;
    }

    let opt_z = -&tab[m][rhs_col];
    if opt_z.is_zero() {
        let mut v_q = vec![zero.clone(); r];
        for (row, &bvar) in basis.iter().enumerate() {
            if bvar < r {
                v_q[bvar] = tab[row][rhs_col].clone();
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
        // Dual chemical potential y_i = 1 - r_{a_i^+} satisfies yᵀ N_j <= -opt_z < 0 for every j
        let mut y_q = Vec::with_capacity(n);
        for i in 0..n {
            y_q.push(&one - &tab[m][col_ap_start + i]);
        }
        let mu_int = scale_q_to_primitive_int(&y_q);
        for j in 0..r {
            let mut dot = zero.clone();
            for (mu_i, row_i) in mu_int.iter().zip(n_irrev.iter()) {
                dot += BigRational::from_integer(mu_i.clone()) * &row_i[j];
            }
            assert!(
                dot.is_negative(),
                "Farkas dual invariant violated at column {}",
                j
            );
        }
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
}
