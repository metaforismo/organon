//! QuickXplain (`O(k log(n/k))`) + Reiter Hitting Set Tree over scientific assumption sets.
//! Scales seamlessly to 500+ assumptions and computes BOTH Minimal Unsatisfiable Subsets (MUS:
//! minimal culprit assumption sets) AND Minimal Correction Subsets (MCS: minimal repairs).

use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, VecDeque};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScalableBlameReport {
    pub falsified: bool,
    pub risk_delta: Option<f64>,
    pub oracle_calls: usize,
    /// Minimal Unsatisfiable Subsets (culprits causing contradiction with empirical data).
    pub minimal_culprits_mus: Vec<Vec<String>>,
    /// Minimal Correction Subsets (minimal assumptions to relax/remove to reconcile theory & data).
    pub minimal_repairs_mcs: Vec<Vec<String>>,
    pub truncated_by_budget: bool,
}

/// QuickXplain (Junker 2004): finds one guaranteed Minimal Unsatisfiable Subset
/// in `O(k log(n/k))` oracle calls.
pub fn quickxplain<F>(candidates: &[String], oracle_is_falsified: &mut F) -> Option<Vec<String>>
where
    F: FnMut(&[String]) -> bool,
{
    if oracle_is_falsified(&[]) {
        return Some(Vec::new());
    }
    if !oracle_is_falsified(candidates) {
        return None;
    }
    Some(qx_rec(&[], &[], candidates, oracle_is_falsified))
}

fn qx_rec<F>(bg: &[String], delta: &[String], cand: &[String], oracle: &mut F) -> Vec<String>
where
    F: FnMut(&[String]) -> bool,
{
    if !delta.is_empty() && oracle(bg) {
        return Vec::new();
    }
    if cand.len() == 1 {
        return cand.to_vec();
    }
    let mid = cand.len() / 2;
    let c1 = &cand[..mid];
    let c2 = &cand[mid..];

    let mut bg_c1 = Vec::with_capacity(bg.len() + c1.len());
    bg_c1.extend_from_slice(bg);
    bg_c1.extend_from_slice(c1);
    let d2 = qx_rec(&bg_c1, c1, c2, oracle);

    let mut bg_d2 = Vec::with_capacity(bg.len() + d2.len());
    bg_d2.extend_from_slice(bg);
    bg_d2.extend_from_slice(&d2);
    let d1 = qx_rec(&bg_d2, &d2, c1, oracle);

    let mut out = d1;
    out.extend(d2);
    out
}

/// Reiter Hitting Set Tree atop QuickXplain with bounded exploration budget.
pub fn compute_scalable_blame<F>(
    assumptions: &[String],
    max_mus: usize,
    max_nodes: usize,
    risk_delta: Option<f64>,
    mut raw_oracle: F,
) -> ScalableBlameReport
where
    F: FnMut(&[String]) -> bool,
{
    let mut calls = 0usize;
    let mut oracle = |subset: &[String]| -> bool {
        calls += 1;
        raw_oracle(subset)
    };

    let Some(first_mus) = quickxplain(assumptions, &mut oracle) else {
        return ScalableBlameReport {
            falsified: false,
            risk_delta,
            oracle_calls: calls,
            minimal_culprits_mus: Vec::new(),
            minimal_repairs_mcs: Vec::new(),
            truncated_by_budget: false,
        };
    };

    let first_set: BTreeSet<String> = first_mus.into_iter().collect();
    if first_set.is_empty() {
        return ScalableBlameReport {
            falsified: true,
            risk_delta,
            oracle_calls: calls,
            minimal_culprits_mus: vec![Vec::new()],
            minimal_repairs_mcs: Vec::new(),
            truncated_by_budget: false,
        };
    }

    let mut found_mus: Vec<BTreeSet<String>> = vec![first_set];
    let mut found_mcs: Vec<BTreeSet<String>> = Vec::new();
    let mut queue: VecDeque<BTreeSet<String>> = VecDeque::new();
    for item in &found_mus[0] {
        let mut s = BTreeSet::new();
        s.insert(item.clone());
        queue.push_back(s);
    }

    let mut visited_paths: BTreeSet<BTreeSet<String>> = BTreeSet::new();
    let mut nodes_explored = 0usize;
    let mut truncated = false;

    while let Some(removed_set) = queue.pop_front() {
        if nodes_explored >= max_nodes || found_mus.len() >= max_mus {
            truncated = true;
            break;
        }
        if !visited_paths.insert(removed_set.clone())
            || found_mcs.iter().any(|mcs| mcs.is_subset(&removed_set))
        {
            continue;
        }
        nodes_explored += 1;

        let reused_mus = found_mus
            .iter()
            .find(|m| m.is_disjoint(&removed_set))
            .cloned();

        let mus_for_node = if let Some(m) = reused_mus {
            Some(m)
        } else {
            let remaining: Vec<String> = assumptions
                .iter()
                .filter(|a| !removed_set.contains(*a))
                .cloned()
                .collect();
            quickxplain(&remaining, &mut oracle).map(|v| {
                let set: BTreeSet<String> = v.into_iter().collect();
                if !found_mus.contains(&set) {
                    found_mus.push(set.clone());
                }
                set
            })
        };

        match mus_for_node {
            None => found_mcs.push(removed_set),
            Some(mus) => {
                for culprit in mus {
                    let mut next = removed_set.clone();
                    next.insert(culprit);
                    queue.push_back(next);
                }
            }
        }
    }

    ScalableBlameReport {
        falsified: true,
        risk_delta,
        oracle_calls: calls,
        minimal_culprits_mus: found_mus
            .into_iter()
            .map(|s| s.into_iter().collect())
            .collect(),
        minimal_repairs_mcs: found_mcs
            .into_iter()
            .map(|s| s.into_iter().collect())
            .collect(),
        truncated_by_budget: truncated,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quickxplain_scales_to_200_assumptions_with_two_overlapping_mus() {
        let assumptions: Vec<String> = (0..200).map(|i| format!("A_{:03}", i)).collect();
        // Two minimal culprits: {A_017, A_042} and {A_042, A_150}
        // Minimal repairs (MCS): {A_042} and {A_017, A_150}
        let report = compute_scalable_blame(&assumptions, 10, 64, Some(0.01), |sub| {
            let has = |k: &str| sub.iter().any(|x| x == k);
            (has("A_017") && has("A_042")) || (has("A_042") && has("A_150"))
        });
        assert!(report.falsified);
        assert_eq!(report.minimal_culprits_mus.len(), 2);
        assert!(report
            .minimal_repairs_mcs
            .contains(&vec!["A_042".to_string()]));
        assert!(report
            .minimal_repairs_mcs
            .contains(&vec!["A_017".to_string(), "A_150".to_string()]));
        assert!(report.oracle_calls < 80);
    }
}
