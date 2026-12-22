//! Symbolic sign algebra, exact differentiation, boundary positivity auditing
//! (covering BOTH irreversible and reversible reactions), Tarjan SCC + Harary 2-coloring.

pub mod jacobian_dim;

use num_traits::Signed;
use organon_ir::{MathExpr, ScientificModel, SpeciesRole};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Sign {
    Zero,
    Pos,
    Neg,
    Unknown,
}

impl Sign {
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        match self {
            Sign::Pos => Sign::Neg,
            Sign::Neg => Sign::Pos,
            other => other,
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn add(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Sign::Zero, x) | (x, Sign::Zero) => x,
            (Sign::Pos, Sign::Pos) => Sign::Pos,
            (Sign::Neg, Sign::Neg) => Sign::Neg,
            _ => Sign::Unknown,
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn mul(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Sign::Zero, _) | (_, Sign::Zero) => Sign::Zero,
            (Sign::Pos, Sign::Pos) | (Sign::Neg, Sign::Neg) => Sign::Pos,
            (Sign::Pos, Sign::Neg) | (Sign::Neg, Sign::Pos) => Sign::Neg,
            _ => Sign::Unknown,
        }
    }
}

/// Evaluate the sign of `expr` under an environment mapping variables to signs.
pub fn eval_sign_with_env(expr: &MathExpr, env: &BTreeMap<String, Sign>) -> Sign {
    match expr {
        MathExpr::Const(c) => {
            if *c > 0.0 {
                Sign::Pos
            } else if *c < 0.0 {
                Sign::Neg
            } else {
                Sign::Zero
            }
        }
        MathExpr::Var(v) => *env.get(v).unwrap_or(&Sign::Unknown),
        MathExpr::Neg(e) => eval_sign_with_env(e, env).neg(),
        MathExpr::Add(xs) => xs
            .iter()
            .fold(Sign::Zero, |acc, x| acc.add(eval_sign_with_env(x, env))),
        MathExpr::Sub(a, b) => eval_sign_with_env(a, env).add(eval_sign_with_env(b, env).neg()),
        MathExpr::Mul(xs) => xs
            .iter()
            .fold(Sign::Pos, |acc, x| acc.mul(eval_sign_with_env(x, env))),
        MathExpr::Div(a, b) => {
            let sb = eval_sign_with_env(b, env);
            if matches!(sb, Sign::Zero | Sign::Unknown) {
                Sign::Unknown
            } else {
                eval_sign_with_env(a, env).mul(sb)
            }
        }
        MathExpr::Pow(base, exp) => {
            let sb = eval_sign_with_env(base, env);
            match (sb, exp.as_ref()) {
                (Sign::Pos, _) => Sign::Pos,
                (Sign::Zero, MathExpr::Const(e)) if *e > 0.0 => Sign::Zero,
                (Sign::Neg, MathExpr::Const(e)) if (e.round() - e).abs() < 1e-12 => {
                    if (e.round() as i64) % 2 == 0 {
                        Sign::Pos
                    } else {
                        Sign::Neg
                    }
                }
                _ => Sign::Unknown,
            }
        }
        MathExpr::Exp(_) => Sign::Pos,
        MathExpr::Ln(_) | MathExpr::Unknown(_) => Sign::Unknown,
    }
}

/// Exact symbolic differentiation with respect to `var`.
pub fn diff(expr: &MathExpr, var: &str) -> MathExpr {
    match expr {
        MathExpr::Const(_) => MathExpr::Const(0.0),
        MathExpr::Var(v) => MathExpr::Const(if v == var { 1.0 } else { 0.0 }),
        MathExpr::Neg(e) => MathExpr::Neg(Box::new(diff(e, var))),
        MathExpr::Add(xs) => MathExpr::Add(xs.iter().map(|x| diff(x, var)).collect()),
        MathExpr::Sub(a, b) => MathExpr::Sub(Box::new(diff(a, var)), Box::new(diff(b, var))),
        MathExpr::Mul(xs) => {
            let mut terms = Vec::new();
            for i in 0..xs.len() {
                let mut prod = Vec::new();
                for (j, x) in xs.iter().enumerate() {
                    if i == j {
                        prod.push(diff(x, var));
                    } else {
                        prod.push(x.clone());
                    }
                }
                terms.push(MathExpr::Mul(prod));
            }
            MathExpr::Add(terms)
        }
        MathExpr::Div(u, v) => {
            let du = diff(u, var);
            let dv = diff(v, var);
            let num = MathExpr::Sub(
                Box::new(MathExpr::Mul(vec![du, *v.clone()])),
                Box::new(MathExpr::Mul(vec![*u.clone(), dv])),
            );
            let den = MathExpr::Pow(v.clone(), Box::new(MathExpr::Const(2.0)));
            MathExpr::Div(Box::new(num), Box::new(den))
        }
        MathExpr::Pow(u, exp) => {
            if let MathExpr::Const(k) = exp.as_ref() {
                MathExpr::Mul(vec![
                    MathExpr::Const(*k),
                    MathExpr::Pow(u.clone(), Box::new(MathExpr::Const(k - 1.0))),
                    diff(u, var),
                ])
            } else {
                MathExpr::Unknown("non_const_pow_diff".to_string())
            }
        }
        MathExpr::Exp(u) => MathExpr::Mul(vec![MathExpr::Exp(u.clone()), diff(u, var)]),
        MathExpr::Ln(u) => MathExpr::Div(Box::new(diff(u, var)), u.clone()),
        MathExpr::Unknown(s) => MathExpr::Unknown(s.clone()),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PositivityBug {
    pub reaction_id: String,
    pub species_id: String,
    pub reversible: bool,
    /// True when the species is a dummy `SBO:0000291` (`EmptySet`) / `null` node exported without
    /// `boundaryCondition="true"`, rather than a kinetic bug on a biological metabolite.
    #[serde(default)]
    pub is_empty_set_placeholder: bool,
    pub message: String,
}

/// Detects boundary positivity violations on BOTH irreversible and reversible reactions:
///   - For a net-consumed reactant `S` (net stoich < 0): at `[S] = 0` with all other states > 0,
///     strictly positive flux `v > 0` drives `d[S]/dt < 0` into negative concentrations!
///   - For a reversible reaction's net-produced product `P` (net stoich > 0): at `[P] = 0`,
///     strictly negative flux `v < 0` drives `d[P]/dt < 0` into negative concentrations!
pub fn audit_boundary_positivity(model: &ScientificModel) -> Vec<PositivityBug> {
    let mut bugs = Vec::new();
    let mut base_env: BTreeMap<String, Sign> = BTreeMap::new();
    for sp in &model.species {
        let sgn = if sp.role == SpeciesRole::BoundaryClamped {
            match sp.initial_value.as_ref() {
                Some(q) if q.is_positive() => Sign::Pos,
                Some(q) if q.is_negative() => Sign::Neg,
                Some(_) => Sign::Zero,
                None => Sign::Unknown,
            }
        } else {
            Sign::Pos
        };
        base_env.insert(sp.id.clone(), sgn);
    }
    for (k, &v) in &model.global_parameters {
        base_env.insert(
            k.clone(),
            if !v.is_finite() {
                Sign::Unknown
            } else if v > 0.0 {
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
        base_env.insert(
            k.clone(),
            if sz.is_finite() && sz > 0.0 {
                Sign::Pos
            } else {
                Sign::Unknown
            },
        );
    }
    let dyn_set: BTreeSet<&str> = model
        .species
        .iter()
        .filter(|s| s.role == SpeciesRole::Dynamic)
        .map(|s| s.id.as_str())
        .collect();

    let empty_set_species: BTreeSet<&str> = model
        .species
        .iter()
        .filter(|s| s.is_empty_set_placeholder())
        .map(|s| s.id.as_str())
        .collect();

    // Track variables defined by algebraic AssignmentRules: in DAE models (e.g. Teusink 2000
    // where ATP = f(P)), an assignment-ruled variable is NOT independent of dynamic species.
    let rule_vars: BTreeSet<&str> = model
        .rules
        .iter()
        .filter(|r| r.kind == "assignmentRule")
        .map(|r| r.variable.as_str())
        .collect();

    for rxn in &model.reactions {
        let Some(ref law) = rxn.kinetic_law else {
            continue;
        };
        let simplified = jacobian_dim::simplify(law);
        let mut rxn_env = base_env.clone();
        for rv in &rule_vars {
            rxn_env.insert((*rv).to_string(), Sign::Unknown);
        }
        for (k, &v) in &rxn.local_parameters {
            rxn_env.insert(
                k.clone(),
                if !v.is_finite() {
                    Sign::Unknown
                } else if v > 0.0 {
                    Sign::Pos
                } else if v < 0.0 {
                    Sign::Neg
                } else {
                    Sign::Zero
                },
            );
        }

        // Compute net stoichiometry per dynamic species touched by this reaction
        let mut net_map: BTreeMap<&str, f64> = BTreeMap::new();
        for r in &rxn.reactants {
            if dyn_set.contains(r.species_id.as_str()) {
                *net_map.entry(r.species_id.as_str()).or_insert(0.0) -= r.stoich_f64();
            }
        }
        for p in &rxn.products {
            if dyn_set.contains(p.species_id.as_str()) {
                *net_map.entry(p.species_id.as_str()).or_insert(0.0) += p.stoich_f64();
            }
        }

        for (sp_id, net) in net_map {
            // Skip species algebraically governed by an SBML assignmentRule (not independent ODE states)
            if rule_vars.contains(sp_id) {
                continue;
            }
            let mut boundary_env = rxn_env.clone();
            boundary_env.insert(sp_id.to_string(), Sign::Zero);
            let sgn = eval_sign_with_env(&simplified, &boundary_env);
            let is_empty = empty_set_species.contains(sp_id);
            let tag = if is_empty {
                "EMPTYSET_MISSING_BC"
            } else {
                "POSITIVITY_VIOLATION"
            };
            if net < -1e-15 && sgn == Sign::Pos {
                bugs.push(PositivityBug {
                    reaction_id: rxn.id.clone(),
                    species_id: sp_id.to_string(),
                    reversible: rxn.reversible,
                    is_empty_set_placeholder: is_empty,
                    message: format!(
                        "{}: reaction '{}' consumes '{}' with v > 0 even at [{}]=0",
                        tag, rxn.id, sp_id, sp_id
                    ),
                });
            } else if rxn.reversible && net > 1e-15 && sgn == Sign::Neg {
                bugs.push(PositivityBug {
                    reaction_id: rxn.id.clone(),
                    species_id: sp_id.to_string(),
                    reversible: true,
                    is_empty_set_placeholder: is_empty,
                    message: format!(
                        "{}: reversible reaction '{}' drains product '{}' with v < 0 even at [{}]=0",
                        tag, rxn.id, sp_id, sp_id
                    ),
                });
            }
        }
    }
    bugs
}

/// Harary / Tarjan SCC witness ready for `.orgnc` and `OrganonKernel.Bio.Thomas`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThomasWitness {
    pub is_dag: bool,
    pub no_negative_cycles: bool,
    pub scc_rank: Vec<usize>,
    pub harary_color: Vec<bool>,
}

/// Compute Tarjan SCC ranks (in ascending topological order) + Harary 2-coloring per SCC.
pub fn compute_thomas_witness(n_nodes: usize, edges: &[(usize, usize, bool)]) -> ThomasWitness {
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n_nodes];
    for &(u, v, is_pos) in edges {
        if u < n_nodes && v < n_nodes {
            adj[u].push((v, is_pos));
        }
    }

    let mut index = 0usize;
    let mut indices = vec![None; n_nodes];
    let mut lowlink = vec![0usize; n_nodes];
    let mut on_stack = vec![false; n_nodes];
    let mut stack = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn strongconnect(
        v: usize,
        adj: &[Vec<(usize, bool)>],
        index: &mut usize,
        indices: &mut [Option<usize>],
        lowlink: &mut [usize],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        sccs: &mut Vec<Vec<usize>>,
    ) {
        indices[v] = Some(*index);
        lowlink[v] = *index;
        *index += 1;
        stack.push(v);
        on_stack[v] = true;
        for &(w, _) in &adj[v] {
            if indices[w].is_none() {
                strongconnect(w, adj, index, indices, lowlink, on_stack, stack, sccs);
                lowlink[v] = lowlink[v].min(lowlink[w]);
            } else if on_stack[w] {
                lowlink[v] = lowlink[v].min(indices[w].unwrap());
            }
        }
        if lowlink[v] == indices[v].unwrap() {
            let mut comp = Vec::new();
            while let Some(w) = stack.pop() {
                on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            sccs.push(comp);
        }
    }

    for v in 0..n_nodes {
        if indices[v].is_none() {
            strongconnect(
                v,
                &adj,
                &mut index,
                &mut indices,
                &mut lowlink,
                &mut on_stack,
                &mut stack,
                &mut sccs,
            );
        }
    }

    let num_scc = sccs.len();
    let mut scc_rank = vec![0usize; n_nodes];
    for (rev_id, comp) in sccs.iter().enumerate() {
        let rank = num_scc - 1 - rev_id;
        for &u in comp {
            scc_rank[u] = rank;
        }
    }

    let is_dag = edges
        .iter()
        .all(|&(u, v, _)| u < n_nodes && v < n_nodes && scc_rank[u] < scc_rank[v]);

    let mut intra_undir: Vec<Vec<(usize, bool)>> = vec![Vec::new(); n_nodes];
    for &(u, v, is_pos) in edges {
        if u < n_nodes && v < n_nodes && scc_rank[u] == scc_rank[v] {
            intra_undir[u].push((v, is_pos));
            intra_undir[v].push((u, is_pos));
        }
    }

    let mut color: Vec<Option<bool>> = vec![None; n_nodes];
    let mut balanced = true;
    for start in 0..n_nodes {
        if color[start].is_some() {
            continue;
        }
        color[start] = Some(false);
        let mut queue = VecDeque::new();
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            let cu = color[u].unwrap();
            for &(v, is_pos) in &intra_undir[u] {
                let expected = if is_pos { cu } else { !cu };
                match color[v] {
                    None => {
                        color[v] = Some(expected);
                        queue.push_back(v);
                    }
                    Some(cv) if cv != expected => {
                        balanced = false;
                    }
                    _ => {}
                }
            }
        }
    }

    ThomasWitness {
        is_dag,
        no_negative_cycles: balanced,
        scc_rank,
        harary_color: color.into_iter().map(|c| c.unwrap_or(false)).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thomas_toggle_switch_vs_repressilator() {
        // Mutual inhibition (0 -| 1, 1 -| 0): 2-edge positive cycle -> no negative cycles!
        let toggle = compute_thomas_witness(2, &[(0, 1, false), (1, 0, false)]);
        assert!(!toggle.is_dag);
        assert!(toggle.no_negative_cycles);

        // Repressilator (0 -| 1 -| 2 -| 0): 3-edge negative cycle -> oscillations structurally permitted!
        let repr = compute_thomas_witness(3, &[(0, 1, false), (1, 2, false), (2, 0, false)]);
        assert!(!repr.is_dag);
        assert!(!repr.no_negative_cycles);
    }

    #[test]
    fn boundary_positivity_catches_real_bug_and_respects_dae_assignment_rules() {
        use organon_ir::{Compartment, ModelRule, Reaction, Species, StoichTerm};
        let mut comps = BTreeMap::new();
        comps.insert(
            "cell".into(),
            Compartment {
                id: "cell".into(),
                size: num_rational::BigRational::from_integer(1.into()),
                constant: true,
                units: None,
            },
        );
        let mut params = BTreeMap::new();
        params.insert("k".into(), 6.0);
        let model = ScientificModel {
            id: "dae_positivity_test".into(),
            name: None,
            compartments: comps,
            global_parameters: params,
            global_parameter_units: BTreeMap::new(),
            unit_definitions: BTreeMap::new(),
            species: vec![
                Species {
                    id: "G6P".into(),
                    name: None,
                    compartment: "cell".into(),
                    role: SpeciesRole::Dynamic,
                    has_only_substance_units: false,
                    initial_value: None,
                    substance_units: None,
                    sbo_term: None,
                },
                Species {
                    id: "P".into(),
                    name: None,
                    compartment: "cell".into(),
                    role: SpeciesRole::Dynamic,
                    has_only_substance_units: false,
                    initial_value: None,
                    substance_units: None,
                    sbo_term: None,
                },
                Species {
                    id: "ATP".into(),
                    name: None,
                    compartment: "cell".into(),
                    role: SpeciesRole::Dynamic,
                    has_only_substance_units: false,
                    initial_value: None,
                    substance_units: None,
                    sbo_term: None,
                },
            ],
            reactions: vec![
                // Genuine bug: constant drain consuming G6P even at [G6P] = 0
                Reaction {
                    id: "vGLYCO".into(),
                    reversible: false,
                    reactants: vec![StoichTerm {
                        species_id: "G6P".into(),
                        stoichiometry: num_rational::BigRational::from_integer(1.into()),
                    }],
                    products: vec![],
                    kinetic_law: Some(MathExpr::Var("k".into())),
                    local_parameters: BTreeMap::new(),
                    local_parameter_units: BTreeMap::new(),
                },
                // Valid DAE coupling: consumes P with rate k * ATP where ATP is set by assignmentRule(P)
                Reaction {
                    id: "vATP".into(),
                    reversible: false,
                    reactants: vec![StoichTerm {
                        species_id: "P".into(),
                        stoichiometry: num_rational::BigRational::from_integer(1.into()),
                    }],
                    products: vec![],
                    kinetic_law: Some(MathExpr::Mul(vec![
                        MathExpr::Var("k".into()),
                        MathExpr::Var("ATP".into()),
                    ])),
                    local_parameters: BTreeMap::new(),
                    local_parameter_units: BTreeMap::new(),
                },
            ],
            rules: vec![ModelRule {
                kind: "assignmentRule".into(),
                variable: "ATP".into(),
                math: Some(MathExpr::Var("P".into())),
            }],
            has_rules: true,
            has_events: false,
            has_delays: false,
            has_stoichiometry_math: false,
            non_integer_stoich_warnings: vec![],
            function_definitions_inlined: 0,
        };
        let bugs = audit_boundary_positivity(&model);
        assert_eq!(bugs.len(), 1);
        assert_eq!(bugs[0].reaction_id, "vGLYCO");
        assert_eq!(bugs[0].species_id, "G6P");
        assert!(!bugs[0].is_empty_set_placeholder);

        // SBO:0000291 EmptySet node missing boundaryCondition="true" MUST be tagged as placeholder,
        // NOT conflated with real biological kinetic bugs.
        let mut empty_model = model;
        empty_model.species[0].sbo_term = Some("SBO:0000291".into());
        let empty_bugs = audit_boundary_positivity(&empty_model);
        assert_eq!(empty_bugs.len(), 1);
        assert!(empty_bugs[0].is_empty_set_placeholder);
        assert!(empty_bugs[0].message.starts_with("EMPTYSET_MISSING_BC"));
    }
}
