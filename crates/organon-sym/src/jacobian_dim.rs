//! Algebraic simplifier, conservative symbolic Jacobian interaction graph extractor
//! (zero false Thomas certificates!), and recursive SI + `10^k` dimensional typechecker.

use crate::{diff, eval_sign_with_env, Sign};
pub use organon_ir::UnitDim;
use organon_ir::{MathExpr, ScientificModel, SpeciesRole};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Exact algebraic simplification prior to sign analysis: eliminates `0*x`, `1*x`, `x+0`, `--x`.
pub fn simplify(expr: &MathExpr) -> MathExpr {
    match expr {
        MathExpr::Neg(e) => match simplify(e) {
            MathExpr::Const(c) => MathExpr::Const(-c),
            MathExpr::Neg(inner) => *inner,
            other => MathExpr::Neg(Box::new(other)),
        },
        MathExpr::Add(xs) => {
            let mut acc_const = 0.0;
            let mut terms = Vec::new();
            for x in xs {
                match simplify(x) {
                    MathExpr::Const(c) => acc_const += c,
                    MathExpr::Add(inner) => terms.extend(inner),
                    other => terms.push(other),
                }
            }
            if acc_const != 0.0 {
                terms.push(MathExpr::Const(acc_const));
            }
            match terms.len() {
                0 => MathExpr::Const(0.0),
                1 => terms.pop().unwrap(),
                _ => MathExpr::Add(terms),
            }
        }
        MathExpr::Sub(a, b) => {
            let sa = simplify(a);
            let sb = simplify(b);
            match (&sa, &sb) {
                (MathExpr::Const(x), MathExpr::Const(y)) => MathExpr::Const(x - y),
                (_, MathExpr::Const(y)) if *y == 0.0 => sa,
                (MathExpr::Const(x), _) if *x == 0.0 => simplify(&MathExpr::Neg(Box::new(sb))),
                _ => MathExpr::Sub(Box::new(sa), Box::new(sb)),
            }
        }
        MathExpr::Mul(xs) => {
            let mut acc_const = 1.0;
            let mut factors = Vec::new();
            for x in xs {
                match simplify(x) {
                    MathExpr::Const(c) => {
                        if c == 0.0 {
                            return MathExpr::Const(0.0);
                        }
                        acc_const *= c;
                    }
                    MathExpr::Mul(inner) => factors.extend(inner),
                    other => factors.push(other),
                }
            }
            if acc_const == 0.0 {
                return MathExpr::Const(0.0);
            }
            if (acc_const - 1.0).abs() > f64::EPSILON || factors.is_empty() {
                factors.insert(0, MathExpr::Const(acc_const));
            }
            match factors.len() {
                1 => factors.pop().unwrap(),
                _ => MathExpr::Mul(factors),
            }
        }
        MathExpr::Div(u, v) => {
            let su = simplify(u);
            let sv = simplify(v);
            if matches!(su, MathExpr::Const(c) if c == 0.0) {
                return MathExpr::Const(0.0);
            }
            if matches!(sv, MathExpr::Const(c) if (c - 1.0).abs() <= f64::EPSILON) {
                return su;
            }
            MathExpr::Div(Box::new(su), Box::new(sv))
        }
        MathExpr::Pow(u, e) => {
            let su = simplify(u);
            let se = simplify(e);
            if matches!(se, MathExpr::Const(c) if c == 0.0) {
                return MathExpr::Const(1.0);
            }
            if matches!(se, MathExpr::Const(c) if (c - 1.0).abs() <= f64::EPSILON) {
                return su;
            }
            MathExpr::Pow(Box::new(su), Box::new(se))
        }
        other => other.clone(),
    }
}

/// Extract the signed interaction graph from the symbolic Jacobian `J_{i,k} = ∂f_i/∂x_k`.
/// CONSERVATIVE: whenever an entry has `Sign::Unknown`, emits BOTH `(k, i, true)` and `(k, i, false)`
/// so Thomas certification can NEVER produce a false impossibility certificate.
/// Self-edges `(i, i)` with strictly negative sign (natural degradation/dilution) are omitted
/// by default for Thomas's 2nd rule unless `include_neg_self_loops` is set.
pub fn extract_conservative_interaction_graph(
    model: &ScientificModel,
) -> (Vec<String>, Vec<(usize, usize, bool)>, usize) {
    extract_conservative_interaction_graph_opts(model, false)
}

pub fn extract_conservative_interaction_graph_opts(
    model: &ScientificModel,
    include_neg_self_loops: bool,
) -> (Vec<String>, Vec<(usize, usize, bool)>, usize) {
    let dyn_species: Vec<String> = model
        .species
        .iter()
        .filter(|s| s.role == SpeciesRole::Dynamic)
        .map(|s| s.id.clone())
        .collect();
    let idx_map: BTreeMap<&str, usize> = dyn_species
        .iter()
        .enumerate()
        .map(|(i, id)| (id.as_str(), i))
        .collect();

    let mut base_env: BTreeMap<String, Sign> = BTreeMap::new();
    for sp in &model.species {
        base_env.insert(sp.id.clone(), Sign::Pos);
    }
    for (k, &v) in &model.global_parameters {
        base_env.insert(
            k.clone(),
            if v > 0.0 {
                Sign::Pos
            } else if v < 0.0 {
                Sign::Neg
            } else {
                Sign::Zero
            },
        );
    }
    for (k, c) in &model.compartments {
        let sz = c.size_f64();
        base_env.insert(k.clone(), if sz > 0.0 { Sign::Pos } else { Sign::Unknown });
    }

    let n = dyn_species.len();
    let mut jac_signs = vec![vec![Sign::Zero; n]; n];

    for rxn in &model.reactions {
        let Some(ref law) = rxn.kinetic_law else {
            continue;
        };
        let mut rxn_env = base_env.clone();
        for (k, &v) in &rxn.local_parameters {
            rxn_env.insert(
                k.clone(),
                if v > 0.0 {
                    Sign::Pos
                } else if v < 0.0 {
                    Sign::Neg
                } else {
                    Sign::Zero
                },
            );
        }
        let mut net_stoich: BTreeMap<usize, f64> = BTreeMap::new();
        for r in &rxn.reactants {
            if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                *net_stoich.entry(i).or_insert(0.0) -= r.stoich_f64();
            }
        }
        for p in &rxn.products {
            if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                *net_stoich.entry(i).or_insert(0.0) += p.stoich_f64();
            }
        }
        for (k, sp_k) in dyn_species.iter().enumerate() {
            let dv_dxk = simplify(&diff(law, sp_k));
            let dv_sign = eval_sign_with_env(&dv_dxk, &rxn_env);
            if dv_sign == Sign::Zero {
                continue;
            }
            for (&i, &nu) in &net_stoich {
                if nu.abs() < 1e-15 {
                    continue;
                }
                let nu_sign = if nu > 0.0 { Sign::Pos } else { Sign::Neg };
                let contrib = nu_sign.mul(dv_sign);
                jac_signs[i][k] = jac_signs[i][k].add(contrib);
            }
        }
    }

    let mut edges = Vec::new();
    let mut ambiguous_count = 0usize;
    for (i, row) in jac_signs.iter().enumerate() {
        for (k, &sgn) in row.iter().enumerate() {
            match sgn {
                Sign::Zero => {}
                Sign::Pos => edges.push((k, i, true)),
                Sign::Neg => {
                    if i != k || include_neg_self_loops {
                        edges.push((k, i, false));
                    }
                }
                Sign::Unknown => {
                    ambiguous_count += 1;
                    edges.push((k, i, true));
                    if i != k || include_neg_self_loops {
                        edges.push((k, i, false));
                    }
                }
            }
        }
    }
    (dyn_species, edges, ambiguous_count)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DimDiagnostic {
    pub context: String,
    pub kind: String,
    pub message: String,
}

/// Recursive SI dimensional + `10^k` scale typechecker over MathML ASTs.
pub fn check_expr_dimensions(
    context: &str,
    expr: &MathExpr,
    env: &BTreeMap<String, UnitDim>,
    diags: &mut Vec<DimDiagnostic>,
) -> Option<UnitDim> {
    match expr {
        MathExpr::Const(_) => Some(UnitDim::DIMENSIONLESS),
        MathExpr::Var(v) => env.get(v).copied(),
        MathExpr::Neg(e) => check_expr_dimensions(context, e, env, diags),
        MathExpr::Add(xs) => {
            let mut expected: Option<UnitDim> = None;
            for x in xs {
                if let Some(d) = check_expr_dimensions(context, x, env, diags) {
                    if let Some(exp) = expected {
                        if !exp.same_physical_dim(&d) {
                            diags.push(DimDiagnostic {
                                context: context.to_string(),
                                kind: "DIMENSION_MISMATCH".to_string(),
                                message: format!(
                                    "Incompatible addition between SI {:?} and {:?}",
                                    exp.to_si_array(),
                                    d.to_si_array()
                                ),
                            });
                        } else if exp.scale_exp10 != d.scale_exp10 {
                            diags.push(DimDiagnostic {
                                context: context.to_string(),
                                kind: "SCALE_MISMATCH".to_string(),
                                message: format!(
                                    "Addition mixes decimal scales 10^{} vs 10^{} (e.g. mM vs uM)",
                                    exp.scale_exp10, d.scale_exp10
                                ),
                            });
                        }
                    } else {
                        expected = Some(d);
                    }
                }
            }
            expected
        }
        MathExpr::Sub(a, b) => check_expr_dimensions(
            context,
            &MathExpr::Add(vec![*a.clone(), *b.clone()]),
            env,
            diags,
        ),
        MathExpr::Mul(xs) => {
            let mut acc = UnitDim::DIMENSIONLESS;
            for x in xs {
                acc = acc.mul(check_expr_dimensions(context, x, env, diags)?);
            }
            Some(acc)
        }
        MathExpr::Div(a, b) => {
            let da = check_expr_dimensions(context, a, env, diags)?;
            let db = check_expr_dimensions(context, b, env, diags)?;
            Some(da.div(db))
        }
        MathExpr::Exp(u) | MathExpr::Ln(u) => {
            let du = check_expr_dimensions(context, u, env, diags)?;
            if !du.is_dimensionless() {
                diags.push(DimDiagnostic {
                    context: context.to_string(),
                    kind: "TRANSCENDENTAL_NON_DIMENSIONLESS".to_string(),
                    message: format!(
                        "Transcendental exp/ln argument has non-zero SI dimension {:?}",
                        du.to_si_array()
                    ),
                });
            }
            Some(UnitDim::DIMENSIONLESS)
        }
        MathExpr::Pow(u, e) => {
            let du = check_expr_dimensions(context, u, env, diags)?;
            if let MathExpr::Const(k) = e.as_ref() {
                if (k.round() - k).abs() < 1e-12 {
                    return Some(du.pow_i8(k.round() as i8));
                }
            }
            if !du.is_dimensionless() {
                diags.push(DimDiagnostic {
                    context: context.to_string(),
                    kind: "FRACTIONAL_OR_SYMBOLIC_POWER_DIM".to_string(),
                    message: format!(
                        "Non-integer exponent applied to dimensional quantity {:?}",
                        du.to_si_array()
                    ),
                });
            }
            Some(UnitDim::DIMENSIONLESS)
        }
        MathExpr::Unknown(_) => None,
    }
}

/// Run dimensional + scale checking across every reaction kinetic law in a model.
pub fn audit_model_dimensions(model: &ScientificModel) -> Vec<DimDiagnostic> {
    let base_env = model.build_unit_env();
    let mut diags = Vec::new();
    if base_env.is_empty() {
        return diags;
    }
    for rxn in &model.reactions {
        let Some(ref law) = rxn.kinetic_law else {
            continue;
        };
        let mut rxn_env = base_env.clone();
        for (pid, u) in &rxn.local_parameter_units {
            if let Some(&dim) = model.unit_definitions.get(u) {
                rxn_env.insert(pid.clone(), dim);
            } else if let Some(dim) = UnitDim::from_sbml_kind(u, 0) {
                rxn_env.insert(pid.clone(), dim);
            }
        }
        let _ = check_expr_dimensions(&rxn.id, law, &rxn_env, &mut diags);
    }
    diags
}
