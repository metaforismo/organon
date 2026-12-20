//! Empirical Falsification & Assumption Blame Engine:
//!   - Exhaustive All-MUS / MCS lattice enumeration (`<= 22` assumptions)
//!   - Scalable QuickXplain `O(k log(n/k))` + Reiter HST (`500+` assumptions)
//!   - Automatic dispatch between both based on regime size.

pub mod quickxplain;

use organon_numerics::Interval;
pub use quickxplain::{compute_scalable_blame, quickxplain, ScalableBlameReport};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExhaustiveBlameReport {
    pub falsified: bool,
    pub all_mus: Vec<Vec<String>>,
    pub minimal_repairs_mcs: Vec<Vec<String>>,
}

/// Exhaustive lattice enumeration for small regimes (`<= 22` assumptions) with monotonic pruning.
pub fn compute_exhaustive_blame<F>(
    assumptions: &[String],
    experimental_bound: Interval,
    mut predict_under: F,
) -> ExhaustiveBlameReport
where
    F: FnMut(&[String]) -> Interval,
{
    let n = assumptions.len();
    assert!(
        n <= 22,
        "Use compute_scalable_blame (QuickXplain + HST) for > 22 assumptions"
    );
    let full_pred = predict_under(assumptions);
    if !full_pred.disjoint(&experimental_bound) {
        return ExhaustiveBlameReport {
            falsified: false,
            all_mus: Vec::new(),
            minimal_repairs_mcs: Vec::new(),
        };
    }

    let mut mus_masks: Vec<u32> = Vec::new();
    for size in 1..=n {
        let mut comb: Vec<usize> = (0..size).collect();
        loop {
            let mut mask = 0u32;
            for &idx in &comb {
                mask |= 1u32 << idx;
            }
            #[allow(clippy::manual_contains)]
            let subsumed = mus_masks.iter().any(|&m| (mask & m) == m);
            if !subsumed {
                let subset: Vec<String> = comb.iter().map(|&i| assumptions[i].clone()).collect();
                let pred = predict_under(&subset);
                if pred.disjoint(&experimental_bound) {
                    mus_masks.push(mask);
                }
            }
            if !next_combination(&mut comb, n) {
                break;
            }
        }
    }

    let mcs_masks = minimal_hitting_sets(&mus_masks, n);
    let decode = |mask: u32| -> Vec<String> {
        (0..n)
            .filter(|&i| (mask & (1u32 << i)) != 0)
            .map(|i| assumptions[i].clone())
            .collect()
    };

    ExhaustiveBlameReport {
        falsified: true,
        all_mus: mus_masks.into_iter().map(decode).collect(),
        minimal_repairs_mcs: mcs_masks.into_iter().map(decode).collect(),
    }
}

fn next_combination(comb: &mut [usize], n: usize) -> bool {
    let k = comb.len();
    for i in (0..k).rev() {
        if comb[i] < n - k + i {
            comb[i] += 1;
            for j in (i + 1)..k {
                comb[j] = comb[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

fn minimal_hitting_sets(sets: &[u32], n: usize) -> Vec<u32> {
    let mut hits: Vec<u32> = vec![0];
    for &s in sets {
        let mut next = Vec::new();
        for h in hits {
            if (h & s) != 0 {
                next.push(h);
            } else {
                for bit in 0..n {
                    let b = 1u32 << bit;
                    if (s & b) != 0 {
                        next.push(h | b);
                    }
                }
            }
        }
        next.sort_unstable();
        next.dedup();
        let mut minimal = Vec::new();
        for cand in next {
            #[allow(clippy::manual_contains)]
            let dominated = minimal.iter().any(|&m| (cand & m) == m);
            if !dominated {
                minimal.push(cand);
            }
        }
        hits = minimal;
    }
    hits
}
