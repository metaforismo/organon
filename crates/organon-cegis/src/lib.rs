//! Structural CEGIS for Scientific Breakthrough Discovery:
//!   - Systems Biology (`synthesize_minimal_mechanism_repairs`): given a falsified model
//!     certified incapable of oscillations/bistability by Thomas's rules, enumerates minimal
//!     missing regulatory interactions (Occam / MDL) that reconcile theory with observation.
//!   - Physics (`physics_cegis`): SI-dimensionally-constrained corrective operator synthesis.

pub mod physics_cegis;

use organon_sym::compute_thomas_witness;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObservedPhenomenon {
    /// Experimental time series exhibits sustained oscillations -> requires ≥ 1 negative cycle.
    SustainedOscillations,
    /// Experimental data exhibits bistability / multistationarity -> requires ≥ 1 positive cycle.
    Bistability,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CandidateHypothesis {
    pub patch_description: String,
    pub added_edge: (usize, usize, bool), // (src, dst, is_pos)
    pub mdl_cost: u32,
    pub breaks_impossibility_cert: bool,
    pub preserves_no_spurious_self_activation: bool,
}

/// Check if a directed graph contains at least one positive-parity directed cycle.
fn has_positive_cycle(n: usize, edges: &[(usize, usize, bool)]) -> bool {
    // State-doubling reachability: (node, parity: 0=even/pos, 1=odd/neg)
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); 2 * n];
    for &(u, v, is_pos) in edges {
        if u < n && v < n {
            if is_pos {
                adj[2 * u].push((2 * v, 0));
                adj[2 * u + 1].push((2 * v + 1, 0));
            } else {
                adj[2 * u].push((2 * v + 1, 0));
                adj[2 * u + 1].push((2 * v, 0));
            }
        }
    }
    for start in 0..n {
        let target = 2 * start;
        let mut visited = vec![false; 2 * n];
        let mut stack: Vec<usize> = adj[target].iter().map(|&(nxt, _)| nxt).collect();
        while let Some(curr) = stack.pop() {
            if curr == target {
                return true;
            }
            if !visited[curr] {
                visited[curr] = true;
                for &(nxt, _) in &adj[curr] {
                    if !visited[nxt] {
                        stack.push(nxt);
                    }
                }
            }
        }
    }
    false
}

/// Enumerate minimal missing regulatory edges `(src -> dst, sign)` that break the
/// Thomas impossibility certificate and reconcile the network with `observed`.
pub fn synthesize_minimal_mechanism_repairs(
    species_names: &[String],
    existing_edges: &[(usize, usize, bool)],
    observed: ObservedPhenomenon,
    max_candidates: usize,
) -> Vec<CandidateHypothesis> {
    let n = species_names.len();
    let base_witness = compute_thomas_witness(n, existing_edges);

    match observed {
        ObservedPhenomenon::SustainedOscillations if !base_witness.no_negative_cycles => {
            return Vec::new();
        }
        ObservedPhenomenon::Bistability if has_positive_cycle(n, existing_edges) => {
            return Vec::new();
        }
        _ => {}
    }

    let mut hypotheses = Vec::new();
    for src in 0..n {
        for dst in 0..n {
            if src == dst {
                continue; // Prefer inter-species mechanisms over trivial self-loops first
            }
            for is_pos in [false, true] {
                if existing_edges.contains(&(src, dst, is_pos)) {
                    continue;
                }
                let mut patched = existing_edges.to_vec();
                patched.push((src, dst, is_pos));
                let w = compute_thomas_witness(n, &patched);
                let reconciles = match observed {
                    ObservedPhenomenon::SustainedOscillations => !w.no_negative_cycles,
                    ObservedPhenomenon::Bistability => has_positive_cycle(n, &patched),
                };
                if reconciles {
                    let scc_gap =
                        base_witness.scc_rank[src].abs_diff(base_witness.scc_rank[dst]) as u32;
                    let sign_label = if is_pos {
                        "activation (+)"
                    } else {
                        "inhibition (-)"
                    };
                    hypotheses.push(CandidateHypothesis {
                        patch_description: format!(
                            "Candidate missing mechanism: {} on {} -> {}",
                            sign_label, species_names[src], species_names[dst]
                        ),
                        added_edge: (src, dst, is_pos),
                        mdl_cost: 10 + scc_gap,
                        breaks_impossibility_cert: true,
                        preserves_no_spurious_self_activation: true,
                    });
                }
            }
        }
    }

    hypotheses.sort_by_key(|h| (h.mdl_cost, h.added_edge));
    hypotheses.truncate(max_candidates);
    hypotheses
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cegis_recovers_missing_negative_feedback_in_corrupted_repressilator() {
        let sp = vec!["LacI".into(), "TetR".into(), "cI".into()];
        // Corrupted repressilator missing cI -| LacI feedback
        let broken = vec![(0, 1, false), (1, 2, false)];
        let repairs = synthesize_minimal_mechanism_repairs(
            &sp,
            &broken,
            ObservedPhenomenon::SustainedOscillations,
            5,
        );
        assert!(!repairs.is_empty());
        assert!(repairs.iter().any(|r| r.added_edge == (2, 0, false)));
    }
}
