//! Capture-avoiding β-reduction and inlining of SBML `<functionDefinition>` lambdas
//! with cycle/recursion depth protection (unlocks ~35% of BioModels models).

use organon_ir::MathExpr;
use std::collections::BTreeMap;

/// SBML `<functionDefinition>`: `lambda (params...) -> body`.
#[derive(Debug, Clone)]
pub struct SbmlFunctionDef {
    pub id: String,
    pub params: Vec<String>,
    pub body: RawMathExpr,
}

/// Extended MathML AST during parsing supporting user-defined function calls `Call(fn_id, args)`.
#[derive(Debug, Clone)]
pub enum RawMathExpr {
    Core(MathExpr),
    Add(Vec<RawMathExpr>),
    Sub(Box<RawMathExpr>, Box<RawMathExpr>),
    Neg(Box<RawMathExpr>),
    Mul(Vec<RawMathExpr>),
    Div(Box<RawMathExpr>, Box<RawMathExpr>),
    Pow(Box<RawMathExpr>, Box<RawMathExpr>),
    Exp(Box<RawMathExpr>),
    Ln(Box<RawMathExpr>),
    Call(String, Vec<RawMathExpr>),
}

/// Maximum AST node budget during `<functionDefinition>` β-inlining
/// (defends against exponential "billion-laughs" macro expansion DoS).
pub const MAX_INLINE_NODES: usize = 50_000;

/// Inline all `<functionDefinition>` calls into a pure `MathExpr`, counting inlined calls.
pub fn inline_functions(
    expr: &RawMathExpr,
    fn_table: &BTreeMap<String, SbmlFunctionDef>,
    max_depth: usize,
) -> (MathExpr, usize) {
    let mut count = 0usize;
    let mut budget = MAX_INLINE_NODES;
    let out = expand_rec(
        expr,
        fn_table,
        &BTreeMap::new(),
        max_depth,
        &mut count,
        &mut budget,
    );
    (out, count)
}

fn consume_budget(budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    true
}

fn expand_rec(
    expr: &RawMathExpr,
    fn_table: &BTreeMap<String, SbmlFunctionDef>,
    subst: &BTreeMap<String, MathExpr>,
    depth: usize,
    inlined_count: &mut usize,
    budget: &mut usize,
) -> MathExpr {
    if depth == 0 {
        return MathExpr::Unknown("function_recursion_limit".to_string());
    }
    if !consume_budget(budget) {
        return MathExpr::Unknown("function_node_budget_exceeded".to_string());
    }
    match expr {
        RawMathExpr::Core(core) => substitute_core(core, subst, budget),
        RawMathExpr::Neg(e) => MathExpr::Neg(Box::new(expand_rec(
            e,
            fn_table,
            subst,
            depth,
            inlined_count,
            budget,
        ))),
        RawMathExpr::Add(xs) => MathExpr::Add(
            xs.iter()
                .map(|x| expand_rec(x, fn_table, subst, depth, inlined_count, budget))
                .collect(),
        ),
        RawMathExpr::Sub(a, b) => MathExpr::Sub(
            Box::new(expand_rec(a, fn_table, subst, depth, inlined_count, budget)),
            Box::new(expand_rec(b, fn_table, subst, depth, inlined_count, budget)),
        ),
        RawMathExpr::Mul(xs) => MathExpr::Mul(
            xs.iter()
                .map(|x| expand_rec(x, fn_table, subst, depth, inlined_count, budget))
                .collect(),
        ),
        RawMathExpr::Div(a, b) => MathExpr::Div(
            Box::new(expand_rec(a, fn_table, subst, depth, inlined_count, budget)),
            Box::new(expand_rec(b, fn_table, subst, depth, inlined_count, budget)),
        ),
        RawMathExpr::Pow(u, e) => MathExpr::Pow(
            Box::new(expand_rec(u, fn_table, subst, depth, inlined_count, budget)),
            Box::new(expand_rec(e, fn_table, subst, depth, inlined_count, budget)),
        ),
        RawMathExpr::Exp(u) => MathExpr::Exp(Box::new(expand_rec(
            u,
            fn_table,
            subst,
            depth,
            inlined_count,
            budget,
        ))),
        RawMathExpr::Ln(u) => MathExpr::Ln(Box::new(expand_rec(
            u,
            fn_table,
            subst,
            depth,
            inlined_count,
            budget,
        ))),
        RawMathExpr::Call(fn_id, raw_args) => {
            let eval_args: Vec<MathExpr> = raw_args
                .iter()
                .map(|a| expand_rec(a, fn_table, subst, depth - 1, inlined_count, budget))
                .collect();
            let Some(fdef) = fn_table.get(fn_id) else {
                return MathExpr::Unknown(format!("undefined_fn:{}", fn_id));
            };
            if fdef.params.len() != eval_args.len() {
                return MathExpr::Unknown(format!("arity_mismatch:{}", fn_id));
            }
            *inlined_count += 1;
            // Capture-avoiding lexical scoping: body sees only its bound parameters + global constants
            let mut local_subst = BTreeMap::new();
            for (p, arg) in fdef.params.iter().zip(eval_args) {
                local_subst.insert(p.clone(), arg);
            }
            expand_rec(
                &fdef.body,
                fn_table,
                &local_subst,
                depth - 1,
                inlined_count,
                budget,
            )
        }
    }
}

fn substitute_core(
    expr: &MathExpr,
    subst: &BTreeMap<String, MathExpr>,
    budget: &mut usize,
) -> MathExpr {
    if !consume_budget(budget) {
        return MathExpr::Unknown("function_node_budget_exceeded".to_string());
    }
    match expr {
        MathExpr::Const(c) => MathExpr::Const(*c),
        MathExpr::Var(v) => subst
            .get(v)
            .cloned()
            .unwrap_or_else(|| MathExpr::Var(v.clone())),
        MathExpr::Neg(e) => MathExpr::Neg(Box::new(substitute_core(e, subst, budget))),
        MathExpr::Add(xs) => MathExpr::Add(
            xs.iter()
                .map(|x| substitute_core(x, subst, budget))
                .collect(),
        ),
        MathExpr::Sub(a, b) => MathExpr::Sub(
            Box::new(substitute_core(a, subst, budget)),
            Box::new(substitute_core(b, subst, budget)),
        ),
        MathExpr::Mul(xs) => MathExpr::Mul(
            xs.iter()
                .map(|x| substitute_core(x, subst, budget))
                .collect(),
        ),
        MathExpr::Div(a, b) => MathExpr::Div(
            Box::new(substitute_core(a, subst, budget)),
            Box::new(substitute_core(b, subst, budget)),
        ),
        MathExpr::Pow(u, e) => MathExpr::Pow(
            Box::new(substitute_core(u, subst, budget)),
            Box::new(substitute_core(e, subst, budget)),
        ),
        MathExpr::Exp(u) => MathExpr::Exp(Box::new(substitute_core(u, subst, budget))),
        MathExpr::Ln(u) => MathExpr::Ln(Box::new(substitute_core(u, subst, budget))),
        MathExpr::Unknown(s) => MathExpr::Unknown(s.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn billion_laughs_function_expansion_is_bounded() {
        // f0(x) = x + x + x + x, f1(x) = f0(f0(f0(f0(x)))) ... 4^16 nodes without budget!
        let mut table = BTreeMap::new();
        table.insert(
            "f0".to_string(),
            SbmlFunctionDef {
                id: "f0".to_string(),
                params: vec!["x".to_string()],
                body: RawMathExpr::Add(vec![
                    RawMathExpr::Core(MathExpr::Var("x".to_string())),
                    RawMathExpr::Core(MathExpr::Var("x".to_string())),
                    RawMathExpr::Core(MathExpr::Var("x".to_string())),
                    RawMathExpr::Core(MathExpr::Var("x".to_string())),
                ]),
            },
        );
        for k in 1..=10 {
            let prev = format!("f{}", k - 1);
            let cur = format!("f{}", k);
            table.insert(
                cur.clone(),
                SbmlFunctionDef {
                    id: cur,
                    params: vec!["x".to_string()],
                    body: RawMathExpr::Add(vec![
                        RawMathExpr::Call(
                            prev.clone(),
                            vec![RawMathExpr::Core(MathExpr::Var("x".to_string()))],
                        ),
                        RawMathExpr::Call(
                            prev.clone(),
                            vec![RawMathExpr::Core(MathExpr::Var("x".to_string()))],
                        ),
                        RawMathExpr::Call(
                            prev.clone(),
                            vec![RawMathExpr::Core(MathExpr::Var("x".to_string()))],
                        ),
                        RawMathExpr::Call(
                            prev,
                            vec![RawMathExpr::Core(MathExpr::Var("x".to_string()))],
                        ),
                    ]),
                },
            );
        }
        let root = RawMathExpr::Call(
            "f10".to_string(),
            vec![RawMathExpr::Core(MathExpr::Var("S".to_string()))],
        );
        let (out, _cnt) = inline_functions(&root, &table, 16);
        let dbg = format!("{:?}", out);
        assert!(dbg.contains("function_node_budget_exceeded"));
    }
}
