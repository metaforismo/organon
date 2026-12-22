//! Dimensionally-Constrained Symbolic Physics CEGIS (Breakthrough Engine for Physics):
//! Generates ONLY dimensionally homogeneous corrective operators `ΔO = c · ∏ q_k^{e_k}`
//! over the 7 SI base dimensions, fits dimensionless coefficients against empirical residuals,
//! and ranks candidates by BIC/MDL parsimony (Occam's Razor / EFT hierarchy).

use organon_ir::UnitDim;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhysicalQuantitySpec {
    pub name: String,
    pub dim: UnitDim,
    pub samples: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhysicsCorrectionHypothesis {
    pub operator_expr: String,
    pub exponents: Vec<(String, i8)>,
    pub fitted_dimensionless_coeff: f64,
    pub residual_rms_before: f64,
    pub residual_rms_after: f64,
    pub improvement_ratio: f64,
    pub mdl_complexity: u32,
}

/// Synthesize minimal dimensionally-homogeneous corrective operators `ΔO = c · ∏ q_k^{e_k}`
/// whose physical dimension EXACTLY matches `target_dim`, ranked by residual explanation & MDL.
pub fn synthesize_dimensional_physics_correction(
    quantities: &[PhysicalQuantitySpec],
    target_dim: UnitDim,
    empirical_residuals: &[f64],
    max_total_degree: i8,
    top_k: usize,
) -> Vec<PhysicsCorrectionHypothesis> {
    let n_pts = empirical_residuals.len();
    if n_pts == 0 || quantities.is_empty() {
        return Vec::new();
    }
    if quantities.iter().any(|q| q.samples.len() != n_pts) {
        return Vec::new();
    }
    let rms_before =
        (empirical_residuals.iter().map(|r| r * r).sum::<f64>() / (n_pts as f64)).sqrt();
    if rms_before == 0.0 || !rms_before.is_finite() {
        return Vec::new();
    }

    let mut exps = vec![0i8; quantities.len()];
    let mut results = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        idx: usize,
        rem_deg: i8,
        curr_dim: UnitDim,
        quantities: &[PhysicalQuantitySpec],
        target_dim: UnitDim,
        residuals: &[f64],
        rms_before: f64,
        exps: &mut [i8],
        out: &mut Vec<PhysicsCorrectionHypothesis>,
    ) {
        if idx == quantities.len() {
            if !curr_dim.same_physical_dim(&target_dim) {
                return;
            }
            let l1: u32 = exps.iter().map(|&e| e.unsigned_abs() as u32).sum();
            if l1 == 0 {
                return;
            }
            let mut phi = vec![1.0f64; residuals.len()];
            for (q_idx, &e) in exps.iter().enumerate() {
                if e == 0 {
                    continue;
                }
                for (p, val) in phi.iter_mut().enumerate() {
                    let x = quantities[q_idx].samples[p];
                    if x == 0.0 && e < 0 {
                        return;
                    }
                    *val *= x.powi(e as i32);
                }
            }
            let denom: f64 = phi.iter().map(|v| v * v).sum();
            if denom <= 0.0 || !denom.is_finite() {
                return;
            }
            let numer: f64 = phi.iter().zip(residuals.iter()).map(|(v, r)| v * r).sum();
            let coeff = numer / denom;
            if !coeff.is_finite() {
                return;
            }
            let mse_after: f64 = phi
                .iter()
                .zip(residuals.iter())
                .map(|(v, r)| {
                    let err = r - coeff * v;
                    err * err
                })
                .sum::<f64>()
                / (residuals.len() as f64);
            let rms_after = mse_after.sqrt();
            let ratio = rms_before / rms_after.max(rms_before * 1e-12).max(f64::MIN_POSITIVE);
            if ratio > 2.0 {
                let mut terms = Vec::new();
                let mut active = Vec::new();
                for (q_idx, &e) in exps.iter().enumerate() {
                    if e != 0 {
                        active.push((quantities[q_idx].name.clone(), e));
                        if e == 1 {
                            terms.push(quantities[q_idx].name.clone());
                        } else {
                            terms.push(format!("{}^{}", quantities[q_idx].name, e));
                        }
                    }
                }
                out.push(PhysicsCorrectionHypothesis {
                    operator_expr: format!("{:.4} * {}", coeff, terms.join(" * ")),
                    exponents: active,
                    fitted_dimensionless_coeff: coeff,
                    residual_rms_before: rms_before,
                    residual_rms_after: rms_after,
                    improvement_ratio: ratio,
                    mdl_complexity: l1,
                });
            }
            return;
        }

        let qdim = quantities[idx].dim;
        for e in -rem_deg..=rem_deg {
            exps[idx] = e;
            let next_dim = UnitDim {
                l: curr_dim.l.saturating_add(qdim.l.saturating_mul(e)),
                m: curr_dim.m.saturating_add(qdim.m.saturating_mul(e)),
                t: curr_dim.t.saturating_add(qdim.t.saturating_mul(e)),
                i: curr_dim.i.saturating_add(qdim.i.saturating_mul(e)),
                theta: curr_dim.theta.saturating_add(qdim.theta.saturating_mul(e)),
                n: curr_dim.n.saturating_add(qdim.n.saturating_mul(e)),
                j: curr_dim.j.saturating_add(qdim.j.saturating_mul(e)),
                scale_exp10: 0,
            };
            dfs(
                idx + 1,
                rem_deg - e.abs(),
                next_dim,
                quantities,
                target_dim,
                residuals,
                rms_before,
                exps,
                out,
            );
        }
        exps[idx] = 0;
    }

    dfs(
        0,
        max_total_degree,
        UnitDim::DIMENSIONLESS,
        quantities,
        target_dim,
        empirical_residuals,
        rms_before,
        &mut exps,
        &mut results,
    );

    results.sort_by(|a, b| {
        let score_a = a.improvement_ratio.ln() - 0.5 * (a.mdl_complexity as f64);
        let score_b = b.improvement_ratio.ln() - 0.5 * (b.mdl_complexity as f64);
        score_b.total_cmp(&score_a)
    });
    results.truncate(top_k);
    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn physics_cegis_recovers_first_relativistic_kinetic_energy_correction() {
        // Relativistic kinetic energy T_rel = (γ - 1) m c² = 1/2 m v² + 3/8 m v⁴ / c² + ...
        // Residual ΔE = T_rel - 1/2 m v² ≈ 0.375 * m * v⁴ * c⁻²
        let c = 3.0e8_f64;
        let ms = vec![1.0, 2.0, 1.5, 0.8, 3.0, 2.5];
        let vs = vec![1.0e7, 2.0e7, 3.0e7, 4.0e7, 5.0e7, 6.0e7];
        let cs = vec![c; ms.len()];
        let residuals: Vec<f64> = ms
            .iter()
            .zip(vs.iter())
            .map(|(&m, &v)| {
                let beta = v / c;
                let gamma = 1.0 / (1.0 - beta * beta).sqrt();
                (gamma - 1.0) * m * c * c - 0.5 * m * v * v
            })
            .collect();

        let qs = vec![
            PhysicalQuantitySpec {
                name: "m".into(),
                dim: UnitDim {
                    m: 1,
                    ..Default::default()
                },
                samples: ms,
            },
            PhysicalQuantitySpec {
                name: "v".into(),
                dim: UnitDim {
                    l: 1,
                    t: -1,
                    ..Default::default()
                },
                samples: vs,
            },
            PhysicalQuantitySpec {
                name: "c".into(),
                dim: UnitDim {
                    l: 1,
                    t: -1,
                    ..Default::default()
                },
                samples: cs,
            },
        ];
        let energy_dim = UnitDim {
            m: 1,
            l: 2,
            t: -2,
            ..Default::default()
        };
        let hyps = synthesize_dimensional_physics_correction(&qs, energy_dim, &residuals, 7, 3);
        assert!(!hyps.is_empty());
        let best = &hyps[0];
        assert!(best.exponents.contains(&("m".into(), 1)));
        assert!(best.exponents.contains(&("v".into(), 4)));
        assert!(best.exponents.contains(&("c".into(), -2)));
        assert!((best.fitted_dimensionless_coeff - 0.375).abs() < 0.02);
    }
}
