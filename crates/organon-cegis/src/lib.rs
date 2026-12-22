//! Structural CEGIS for Scientific Breakthrough Discovery:
//!   - Systems Biology (`synthesize_minimal_mechanism_repairs`): given a falsified model
//!     certified incapable of oscillations/bistability by Thomas's rules, enumerates minimal
//!     missing regulatory interactions (Occam / MDL with source-sink cascade closure,
//!     shortest newly created feedback cycle length, and 2-edge fallback) that reconcile
//!     theory with observation.
//!   - Physics (`physics_cegis`): SI-dimensionally-constrained corrective operator synthesis.

pub mod physics_cegis;

use organon_sym::compute_thomas_witness;
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;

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
    pub added_edge: (usize, usize, bool), // primary (src, dst, is_pos)
    #[serde(default)]
    pub additional_edges: Vec<(usize, usize, bool)>,
    #[serde(default)]
    pub cycle_length: usize,
    #[serde(default)]
    pub closes_source_to_sink: bool,
    pub mdl_cost: u32,
    pub breaks_impossibility_cert: bool,
    pub preserves_no_spurious_self_activation: bool,
}

/// Check if a directed graph contains at least one ELEMENTARY (simple) positive-parity directed cycle.
/// CRITICAL: Traversing a negative cycle twice yields an even closed walk (`(-1)^2 = +1`), which is
/// NOT a positive circuit under Thomas's 1st rule! We therefore enforce vertex-disjointness (`in_path`)
/// on the original `n`-node graph (Johnson-style root-ordered simple-cycle search).
pub fn has_positive_cycle(n: usize, edges: &[(usize, usize, bool)]) -> bool {
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n];
    for &(u, v, is_pos) in edges {
        if u < n && v < n {
            adj[u].push((v, is_pos));
        }
    }
    // Quick self-loop check
    for (u, nbrs) in adj.iter().enumerate() {
        if nbrs.iter().any(|&(v, p)| v == u && p) {
            return true;
        }
    }

    fn dfs(
        start: usize,
        u: usize,
        neg_parity: bool,
        adj: &[Vec<(usize, bool)>],
        in_path: &mut [bool],
        steps_left: &mut usize,
    ) -> bool {
        if *steps_left == 0 {
            return false;
        }
        *steps_left -= 1;
        for &(v, is_pos) in &adj[u] {
            if v < start {
                continue; // canonical root ordering avoids re-exploring cycles
            }
            let next_neg = if is_pos { neg_parity } else { !neg_parity };
            if v == start {
                if !next_neg {
                    return true;
                }
            } else if !in_path[v] {
                in_path[v] = true;
                if dfs(start, v, next_neg, adj, in_path, steps_left) {
                    return true;
                }
                in_path[v] = false;
            }
        }
        false
    }

    let mut in_path = vec![false; n];
    let mut budget = 200_000usize;
    for start in 0..n {
        in_path[start] = true;
        if dfs(start, start, false, &adj, &mut in_path, &mut budget) {
            return true;
        }
        in_path[start] = false;
    }
    false
}

/// Shortest directed cycle length passing through `(src -> dst, is_pos)` with desired parity
/// (`want_negative = true` for odd negatives, `false` for even negatives).
fn shortest_cycle_len_via(
    n: usize,
    existing_edges: &[(usize, usize, bool)],
    src: usize,
    dst: usize,
    is_pos: bool,
    want_negative: bool,
) -> Option<usize> {
    // Need a directed path from `dst` back to `src` whose parity combined with `is_pos` matches `want_negative`.
    let need_path_neg = if is_pos {
        want_negative
    } else {
        !want_negative
    };
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n];
    for &(u, v, p) in existing_edges {
        if u < n && v < n {
            adj[u].push((v, p));
        }
    }
    let start_state = 2 * dst; // parity 0 (even)
    let target_state = 2 * src + usize::from(need_path_neg);
    if start_state == target_state {
        return Some(1);
    }
    let mut dist = vec![usize::MAX; 2 * n];
    let mut q = VecDeque::new();
    dist[start_state] = 0;
    q.push_back(start_state);
    while let Some(st) = q.pop_front() {
        let u = st / 2;
        let par = st % 2;
        let d = dist[st];
        for &(v, p) in &adj[u] {
            let npar = if p { par } else { 1 - par };
            let nst = 2 * v + npar;
            if dist[nst] == usize::MAX {
                dist[nst] = d + 1;
                if nst == target_state {
                    return Some(d + 2); // path len (d+1) + added edge (1)
                }
                q.push_back(nst);
            }
        }
    }
    None
}

/// Enumerate minimal missing regulatory edges `(src -> dst, sign)` that break the
/// Thomas impossibility certificate and reconcile the network with `observed`.
///
/// Ranking uses principled graph-theoretic MDL:
///   - Base complexity `10` per added mechanism
///   - Cascade closure bonus (`-3`) when closing a dangling sink (`out_deg=0`) back to a
///     dangling source (`in_deg=0`), prioritizing global feedback loop completion (e.g. cI -| LacI)
///   - Cycle length penalty (`+cycle_length`) favoring parsimonious minimal loops
///   - Automatic 2-edge fallback when no 1-edge inter-species repair can break impossibility.
pub fn synthesize_minimal_mechanism_repairs(
    species_names: &[String],
    existing_edges: &[(usize, usize, bool)],
    observed: ObservedPhenomenon,
    max_candidates: usize,
) -> Vec<CandidateHypothesis> {
    let n = species_names.len();
    if n == 0 || max_candidates == 0 {
        return Vec::new();
    }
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

    let mut in_deg = vec![0usize; n];
    let mut out_deg = vec![0usize; n];
    for &(u, v, _) in existing_edges {
        if u < n && v < n && u != v {
            out_deg[u] += 1;
            in_deg[v] += 1;
        }
    }

    let want_neg = observed == ObservedPhenomenon::SustainedOscillations;
    let mut hypotheses = Vec::new();

    // Pass 1: single inter-species edges (O(n^2) reachability with exact Thomas verification)
    for src in 0..n {
        for dst in 0..n {
            if src == dst {
                continue;
            }
            for is_pos in [false, true] {
                if existing_edges.contains(&(src, dst, is_pos)) {
                    continue;
                }
                let Some(cyc_len) =
                    shortest_cycle_len_via(n, existing_edges, src, dst, is_pos, want_neg)
                else {
                    continue;
                };
                // Double-check against authoritative Thomas certificate solver
                let mut patched = existing_edges.to_vec();
                patched.push((src, dst, is_pos));
                let reconciles = match observed {
                    ObservedPhenomenon::SustainedOscillations => {
                        !compute_thomas_witness(n, &patched).no_negative_cycles
                    }
                    ObservedPhenomenon::Bistability => has_positive_cycle(n, &patched),
                };
                if reconciles {
                    let closes_source_to_sink = out_deg[src] == 0 && in_deg[dst] == 0;
                    let closure_bonus: u32 = if closes_source_to_sink { 3 } else { 0 };
                    let mdl_cost = (10 + cyc_len as u32).saturating_sub(closure_bonus);
                    let sign_label = if is_pos {
                        "activation (+)"
                    } else {
                        "inhibition (-)"
                    };
                    hypotheses.push(CandidateHypothesis {
                        patch_description: format!(
                            "Candidate missing mechanism: {} on {} -> {} (closes {}-node {} feedback cycle)",
                            sign_label,
                            species_names[src],
                            species_names[dst],
                            cyc_len,
                            if want_neg { "negative" } else { "positive" }
                        ),
                        added_edge: (src, dst, is_pos),
                        additional_edges: Vec::new(),
                        cycle_length: cyc_len,
                        closes_source_to_sink,
                        mdl_cost,
                        breaks_impossibility_cert: true,
                        preserves_no_spurious_self_activation: true,
                    });
                }
            }
        }
    }

    // Pass 2: if NO 1-edge inter-species repair exists (e.g., completely disconnected or two-hop deletion),
    // synthesize minimal 2-edge feedback pairs `(u -> v, v -> u)` reconciling the observed phenomenon.
    if hypotheses.is_empty() && n >= 2 {
        let pair_signs: &[(bool, bool)] = if want_neg {
            &[(true, false), (false, true)]
        } else {
            &[(true, true), (false, false)]
        };
        let cap = n.min(24);
        'outer: for u in 0..cap {
            for v in (u + 1)..cap {
                for &(s1, s2) in pair_signs {
                    if existing_edges.contains(&(u, v, s1)) || existing_edges.contains(&(v, u, s2))
                    {
                        continue;
                    }
                    let mut patched = existing_edges.to_vec();
                    patched.push((u, v, s1));
                    patched.push((v, u, s2));
                    let reconciles = match observed {
                        ObservedPhenomenon::SustainedOscillations => {
                            !compute_thomas_witness(n, &patched).no_negative_cycles
                        }
                        ObservedPhenomenon::Bistability => has_positive_cycle(n, &patched),
                    };
                    if reconciles {
                        let l1 = if s1 { "+" } else { "-" };
                        let l2 = if s2 { "+" } else { "-" };
                        hypotheses.push(CandidateHypothesis {
                            patch_description: format!(
                                "2-edge missing feedback loop: {} ({})-> {} and {} ({})-> {}",
                                species_names[u],
                                l1,
                                species_names[v],
                                species_names[v],
                                l2,
                                species_names[u]
                            ),
                            added_edge: (u, v, s1),
                            additional_edges: vec![(v, u, s2)],
                            cycle_length: 2,
                            closes_source_to_sink: false,
                            mdl_cost: 22,
                            breaks_impossibility_cert: true,
                            preserves_no_spurious_self_activation: true,
                        });
                        if hypotheses.len() >= max_candidates * 2 {
                            break 'outer;
                        }
                    }
                }
            }
        }
    }

    hypotheses.sort_by_key(|h| {
        (
            h.mdl_cost,
            !h.closes_source_to_sink,
            h.cycle_length,
            h.added_edge,
        )
    });
    hypotheses.truncate(max_candidates);
    hypotheses
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cegis_ranks_ground_truth_ci_to_laci_first_in_corrupted_repressilator() {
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
        // Source-to-sink cascade closure ranks true cI -| LacI FIRST!
        assert_eq!(repairs[0].added_edge, (2, 0, false));
        assert!(repairs[0].closes_source_to_sink);
        assert_eq!(repairs[0].cycle_length, 3);
        // Must also recover activation-sign negative-cycle repairs (TetR (+)-> LacI closes 0 -| 1 -> 0)
        assert!(
            repairs.iter().any(|r| r.added_edge == (1, 0, true)),
            "Missing positive-sign negative-feedback repair TetR (+)-> LacI in {:?}",
            repairs
        );
    }

    #[test]
    fn pure_negative_cycle_has_no_positive_cycle() {
        // Pure 2-node negative feedback loop (0 -| 1 -> 0): traversing twice is an even walk,
        // NOT a simple positive circuit!
        assert!(!has_positive_cycle(2, &[(0, 1, false), (1, 0, true)]));
        // Pure 3-node Repressilator (0 -| 1 -| 2 -| 0): odd negative cycle only -> no positive circuit
        assert!(!has_positive_cycle(
            3,
            &[(0, 1, false), (1, 2, false), (2, 0, false)]
        ));
        // Mutual inhibition toggle switch (0 -| 1 -| 0): simple positive cycle!
        assert!(has_positive_cycle(2, &[(0, 1, false), (1, 0, false)]));
    }

    #[test]
    fn cegis_synthesizes_two_edge_repair_when_single_edge_impossible() {
        let sp = vec!["A".into(), "B".into()];
        let empty: Vec<(usize, usize, bool)> = vec![];
        let repairs = synthesize_minimal_mechanism_repairs(
            &sp,
            &empty,
            ObservedPhenomenon::SustainedOscillations,
            4,
        );
        assert!(!repairs.is_empty());
        assert_eq!(repairs[0].additional_edges.len(), 1);
        assert!(repairs[0].breaks_impossibility_cert);
    }
}
