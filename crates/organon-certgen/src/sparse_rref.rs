//! Sparse fraction-free Markowitz RREF over `BigInt` with per-row GCD reduction
//! (scales to genome-scale metabolic models like Recon3D without coefficient swell)
//! + Wegscheider Detailed Balance Auditor on closed internal reversible cycles.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Divide a sparse integer row by the GCD of its entries to prevent coefficient swell.
fn normalize_sparse_row(row: &mut BTreeMap<usize, BigInt>) {
    row.retain(|_, v| !v.is_zero());
    let mut g = BigInt::zero();
    for v in row.values() {
        g = g.gcd(&v.abs());
        if g.is_one() {
            return;
        }
    }
    if !g.is_zero() && !g.is_one() {
        for v in row.values_mut() {
            *v = &*v / &g;
        }
    }
}

/// Compute a primitive integer basis for the exact right nullspace `ker(A) = { x ∈ ℤ^n_cols : A x = 0 }`
/// using sparse fraction-free Gaussian elimination on `BigInt` with Markowitz minimum fill-in pivoting
/// and per-row GCD reduction. Scales to 10,000+ column genome-scale matrices without dense allocations.
pub fn sparse_exact_right_nullspace(
    n_cols: usize,
    sparse_rows: &[Vec<(usize, BigInt)>],
) -> Vec<Vec<(usize, BigInt)>> {
    let mut rows: Vec<BTreeMap<usize, BigInt>> = sparse_rows
        .iter()
        .map(|r| {
            let mut m = BTreeMap::new();
            for (c, v) in r {
                if !v.is_zero() {
                    *m.entry(*c).or_insert_with(BigInt::zero) += v;
                }
            }
            normalize_sparse_row(&mut m);
            m
        })
        .filter(|m| !m.is_empty())
        .collect();

    let n_rows = rows.len();
    let mut row_used = vec![false; n_rows];
    let mut pivots: Vec<(usize, usize)> = Vec::new();

    loop {
        let mut col_counts: BTreeMap<usize, usize> = BTreeMap::new();
        for (r_idx, row) in rows.iter().enumerate() {
            if !row_used[r_idx] {
                for &c in row.keys() {
                    *col_counts.entry(c).or_insert(0) += 1;
                }
            }
        }
        if col_counts.is_empty() {
            break;
        }

        let mut best: Option<(usize, usize, usize)> = None;
        for (r_idx, row) in rows.iter().enumerate() {
            if row_used[r_idx] || row.is_empty() {
                continue;
            }
            let r_deg = row.len().saturating_sub(1);
            for &c in row.keys() {
                let c_deg = col_counts[&c].saturating_sub(1);
                let score = r_deg * c_deg;
                if best.map(|(_, _, b)| score < b).unwrap_or(true) {
                    best = Some((r_idx, c, score));
                    if score == 0 {
                        break;
                    }
                }
            }
            if matches!(best, Some((_, _, 0))) {
                break;
            }
        }

        let Some((piv_r, piv_c, _)) = best else {
            break;
        };
        row_used[piv_r] = true;
        pivots.push((piv_r, piv_c));
        let piv_row = rows[piv_r].clone();
        let piv_val = piv_row[&piv_c].clone();

        for (r_idx, row_map) in rows.iter_mut().enumerate() {
            if r_idx == piv_r {
                continue;
            }
            let Some(target_val) = row_map.get(&piv_c).cloned() else {
                continue;
            };
            if target_val.is_zero() {
                continue;
            }
            let g = piv_val.abs().gcd(&target_val.abs());
            let mult_row = &piv_val / &g;
            let mult_piv = &target_val / &g;
            for v in row_map.values_mut() {
                *v = &*v * &mult_row;
            }
            for (&c, pv) in &piv_row {
                let sub = pv * &mult_piv;
                let entry = row_map.entry(c).or_insert_with(BigInt::zero);
                *entry -= sub;
            }
            normalize_sparse_row(row_map);
        }
    }

    let mut is_pivot_col = vec![false; n_cols];
    for &(_, pc) in &pivots {
        if pc < n_cols {
            is_pivot_col[pc] = true;
        }
    }

    let mut basis = Vec::new();
    for (free_c, &is_piv) in is_pivot_col.iter().enumerate() {
        if is_piv {
            continue;
        }
        let mut vec_q: BTreeMap<usize, BigRational> = BTreeMap::new();
        vec_q.insert(free_c, BigRational::one());
        for &(pr, pc) in &pivots {
            if let Some(a_free) = rows[pr].get(&free_c) {
                if !a_free.is_zero() {
                    let a_piv = &rows[pr][&pc];
                    vec_q.insert(pc, BigRational::new(-a_free.clone(), a_piv.clone()));
                }
            }
        }
        let mut lcm_den = BigInt::one();
        for q in vec_q.values() {
            lcm_den = lcm_den.lcm(q.denom());
        }
        let scale = BigRational::from_integer(lcm_den);
        let mut ints: BTreeMap<usize, BigInt> = vec_q
            .into_iter()
            .map(|(k, q)| (k, (q * &scale).to_integer()))
            .collect();
        normalize_sparse_row(&mut ints);
        if let Some((_, first_v)) = ints.iter().next() {
            if first_v.is_negative() {
                for v in ints.values_mut() {
                    *v = -&*v;
                }
            }
        }
        basis.push(ints.into_iter().collect());
    }
    basis
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WegscheiderViolation {
    pub cycle_index: usize,
    pub cycle_reactions: Vec<(String, String)>,
    /// `|ln(∏ K_eq^{w_j})|`; `0.0` indicates exact detailed balance.
    pub exact_keq_product_mismatch: f64,
}

/// Wegscheider Detailed Balance Auditor on pre-computed exact nullspace cycles.
/// Avoids recomputing `sparse_exact_right_nullspace` when the caller already needs the cycle basis.
pub fn audit_wegscheider_from_cycles(
    rev_rxn_ids: &[String],
    cycles: &[Vec<(usize, BigInt)>],
    k_eq_by_rxn: &[Option<f64>],
    log_tolerance: f64,
) -> Vec<WegscheiderViolation> {
    let mut violations = Vec::new();
    for (c_idx, cycle) in cycles.iter().enumerate() {
        let mut log_prod = 0.0f64;
        let mut all_known = true;
        let mut desc = Vec::new();
        for (r_idx, w) in cycle {
            let Some(keq) = k_eq_by_rxn.get(*r_idx).and_then(|o| *o) else {
                all_known = false;
                break;
            };
            if keq <= 0.0 || !keq.is_finite() {
                all_known = false;
                break;
            }
            let Some(w_f64) = w.to_f64() else {
                all_known = false;
                break;
            };
            if !w_f64.is_finite() {
                all_known = false;
                break;
            }
            let Some(rxn_id) = rev_rxn_ids.get(*r_idx) else {
                all_known = false;
                break;
            };
            log_prod += w_f64 * keq.ln();
            desc.push((rxn_id.clone(), w.to_string()));
        }
        if all_known && log_prod.is_finite() && log_prod.abs() > log_tolerance {
            violations.push(WegscheiderViolation {
                cycle_index: c_idx,
                cycle_reactions: desc,
                exact_keq_product_mismatch: log_prod.abs(),
            });
        }
    }
    violations
}

/// Wegscheider Detailed Balance Auditor (2nd Law on closed internal reversible cycles):
/// For every closed internal reversible cycle `w ∈ ker(N_rev)`, thermodynamics requires
/// `∏_j K_{eq,j}^{w_j} = 1` (i.e. `∑ w_j ln(K_{eq,j}) = 0`).
pub fn audit_wegscheider_detailed_balance(
    rev_rxn_ids: &[String],
    rev_stoich_rows_by_species: &[Vec<(usize, BigInt)>],
    k_eq_by_rxn: &[Option<f64>],
    log_tolerance: f64,
) -> Vec<WegscheiderViolation> {
    let n_rev = rev_rxn_ids.len();
    let cycles = sparse_exact_right_nullspace(n_rev, rev_stoich_rows_by_species);
    audit_wegscheider_from_cycles(rev_rxn_ids, &cycles, k_eq_by_rxn, log_tolerance)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wegscheider_catches_broken_reversible_cycle() {
        // Closed cycle: A <-> B (K1=2), B <-> C (K2=3), C <-> A (K3=5) -> K1*K2*K3 = 30 != 1!
        let ids = vec!["R1".into(), "R2".into(), "R3".into()];
        let rows = vec![
            vec![(0, BigInt::from(-1)), (2, BigInt::from(1))], // A
            vec![(0, BigInt::from(1)), (1, BigInt::from(-1))], // B
            vec![(1, BigInt::from(1)), (2, BigInt::from(-1))], // C
        ];
        let viols = audit_wegscheider_detailed_balance(
            &ids,
            &rows,
            &[Some(2.0), Some(3.0), Some(5.0)],
            1e-6,
        );
        assert_eq!(viols.len(), 1);
        assert!((viols[0].exact_keq_product_mismatch - 30.0f64.ln()).abs() < 1e-9);

        // Balanced cycle: K1=2, K2=3, K3=1/6 -> product = 1
        let ok = audit_wegscheider_detailed_balance(
            &ids,
            &rows,
            &[Some(2.0), Some(3.0), Some(1.0 / 6.0)],
            1e-6,
        );
        assert!(ok.is_empty());
    }
}
