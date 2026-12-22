//! Active Optimal Experimental Design (OED):
//! Given `K` surviving scientific hypotheses (e.g. candidate mechanisms synthesized by
//! `organon-cegis`), selects the laboratory experiment `u*` that maximizes GUARANTEED
//! worst-case falsification under certified sensor uncertainty `±σ_lab`.

use organon_numerics::Interval;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExperimentCandidate {
    pub experiment_id: String,
    pub control_description: String,
    pub lab_cost: f64,
    /// Certified sensor error half-width at calibration risk `δ`.
    pub sensor_half_width: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscriminatingExperimentPlan {
    pub best_experiment_id: String,
    pub control_description: String,
    /// Guaranteed minimum number of competing hypotheses formally falsified
    /// regardless of which real measurement outcome occurs!
    pub worst_case_hypotheses_falsified: usize,
    pub separated_pairs: usize,
    pub total_pairs: usize,
    pub min_separation_margin: f64,
    pub information_per_cost: f64,
}

/// Select the experiment maximizing guaranteed worst-case hypothesis elimination
/// (exact sweep-line interval max-clique on sensor-inflated prediction intervals).
pub fn design_optimal_falsification_experiment<F>(
    hypotheses: &[String],
    experiments: &[ExperimentCandidate],
    mut predict_interval: F,
) -> Option<DiscriminatingExperimentPlan>
where
    F: FnMut(&str, &ExperimentCandidate) -> Interval,
{
    let k = hypotheses.len();
    if k < 2 || experiments.is_empty() {
        return None;
    }
    let total_pairs = k * (k - 1) / 2;
    let mut best: Option<DiscriminatingExperimentPlan> = None;

    for exp in experiments {
        if !exp.sensor_half_width.is_finite()
            || exp.sensor_half_width < 0.0
            || !exp.lab_cost.is_finite()
        {
            continue;
        }
        let preds: Vec<Interval> = hypotheses
            .iter()
            .map(|h| predict_interval(h, exp))
            .collect();

        // Any measurement `[y - σ, y + σ]` intersects `[lo_i, hi_i]` iff `y ∈ [lo_i - σ, hi_i + σ]`.
        // The max number of simultaneously surviving hypotheses is the max overlap (interval clique).
        let mut events: Vec<(f64, i32)> = Vec::with_capacity(2 * k);
        for p in &preds {
            events.push((p.lo - exp.sensor_half_width, 1));
            events.push((p.hi + exp.sensor_half_width, -1));
        }
        events.sort_by(|a, b| a.0.total_cmp(&b.0).then_with(|| b.1.cmp(&a.1)));

        let mut active = 0i32;
        let mut max_surviving = 0usize;
        for (_, delta) in events {
            active += delta;
            let active_u = active.max(0) as usize;
            if active_u > max_surviving {
                max_surviving = active_u;
            }
        }
        let worst_case_falsified = k.saturating_sub(max_surviving);

        let required_gap = 2.0 * exp.sensor_half_width;
        let mut separated_pairs = 0usize;
        let mut min_margin = f64::INFINITY;
        for i in 0..k {
            for j in (i + 1)..k {
                let gap = (preds[j].lo - preds[i].hi).max(preds[i].lo - preds[j].hi);
                if gap > required_gap {
                    separated_pairs += 1;
                    let margin = gap - required_gap;
                    if margin < min_margin {
                        min_margin = margin;
                    }
                }
            }
        }
        if !min_margin.is_finite() {
            min_margin = 0.0;
        }

        let cost = exp.lab_cost.max(1e-9);
        let score = (worst_case_falsified as f64 + 0.01 * (separated_pairs as f64)) / cost;
        let candidate = DiscriminatingExperimentPlan {
            best_experiment_id: exp.experiment_id.clone(),
            control_description: exp.control_description.clone(),
            worst_case_hypotheses_falsified: worst_case_falsified,
            separated_pairs,
            total_pairs,
            min_separation_margin: min_margin,
            information_per_cost: score,
        };

        let is_better = match &best {
            None => true,
            Some(curr) => {
                (
                    candidate.worst_case_hypotheses_falsified,
                    candidate.separated_pairs,
                ) > (curr.worst_case_hypotheses_falsified, curr.separated_pairs)
                    || ((
                        candidate.worst_case_hypotheses_falsified,
                        candidate.separated_pairs,
                    ) == (curr.worst_case_hypotheses_falsified, curr.separated_pairs)
                        && candidate.information_per_cost > curr.information_per_cost)
            }
        };
        if is_better {
            best = Some(candidate);
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oed_selects_fully_separating_experiment() {
        let hyps = vec!["H1".into(), "H2".into(), "H3".into()];
        let exps = vec![
            ExperimentCandidate {
                experiment_id: "exp_ambig".into(),
                control_description: "Low-dose assay".into(),
                lab_cost: 1.0,
                sensor_half_width: 0.2,
            },
            ExperimentCandidate {
                experiment_id: "exp_discrim".into(),
                control_description: "Knockout + pulse perturbation".into(),
                lab_cost: 2.0,
                sensor_half_width: 0.1,
            },
        ];
        let plan = design_optimal_falsification_experiment(&hyps, &exps, |h, e| {
            if e.experiment_id == "exp_ambig" {
                Interval::new(1.0, 1.2)
            } else {
                match h {
                    "H1" => Interval::new(0.0, 0.2),
                    "H2" => Interval::new(1.0, 1.2),
                    _ => Interval::new(2.0, 2.2),
                }
            }
        })
        .unwrap();
        assert_eq!(plan.best_experiment_id, "exp_discrim");
        assert_eq!(plan.worst_case_hypotheses_falsified, 2);
        assert_eq!(plan.separated_pairs, 3);
    }

    #[test]
    fn oed_accounts_for_sensor_half_width_overlap_on_knife_edge_intervals() {
        // Raw predictions [0.0, 0.1] and [0.3, 0.4] are disjoint (gap = 0.2),
        // BUT with sensor_half_width = 0.15, inflated intervals overlap (2*0.15 = 0.30 > 0.20),
        // so worst_case_hypotheses_falsified MUST be 0 (not 1!).
        let hyps = vec!["H1".into(), "H2".into()];
        let exps = vec![ExperimentCandidate {
            experiment_id: "noisy_sensor".into(),
            control_description: "Noisy fluorescence assay".into(),
            lab_cost: 1.0,
            sensor_half_width: 0.15,
        }];
        let plan = design_optimal_falsification_experiment(&hyps, &exps, |h, _| match h {
            "H1" => Interval::new(0.0, 0.1),
            _ => Interval::new(0.3, 0.4),
        })
        .unwrap();
        assert_eq!(plan.worst_case_hypotheses_falsified, 0);
        assert_eq!(plan.separated_pairs, 0);
    }
}
