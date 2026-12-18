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

/// Inline all `<functionDefinition>` calls into a pure `MathExpr`, counting inlined calls.
pub fn inline_functions(
    expr: &RawMathExpr,
    fn_table: &BTreeMap<String, SbmlFunctionDef>,
    max_depth: usize,
) -> (MathExpr, usize) {
    let mut count = 0usize;
    let out = expand_rec(expr, fn_table, &BTreeMap::new(), max_depth, &mut count);
    (out, count)
}

fn expand_rec(
    expr: &RawMathExpr,
    fn_table: &BTreeMap<String, SbmlFunctionDef>,
    subst: &BTreeMap<String, MathExpr>,
    depth: usize,
    inlined_count: &mut usize,
) -> MathExpr {
    if depth == 0 {
        return MathExpr::Unknown("function_recursion_limit".to_string());
    }
    match expr {
        RawMathExpr::Core(core) => substitute_core(core, subst),
        RawMathExpr::Neg(e) => MathExpr::Neg(Box::new(expand_rec(
            e,
            fn_table,
            subst,
            depth,
            inlined_count,
        ))),
        RawMathExpr::Add(xs) => MathExpr::Add(
            xs.iter()
                .map(|x| expand_rec(x, fn_table, subst, depth, inlined_count))
                .collect(),
        ),
        RawMathExpr::Sub(a, b) => MathExpr::Sub(
            Box::new(expand_rec(a, fn_table, subst, depth, inlined_count)),
            Box::new(expand_rec(b, fn_table, subst, depth, inlined_count)),
        ),
        RawMathExpr::Mul(xs) => MathExpr::Mul(
            xs.iter()
                .map(|x| expand_rec(x, fn_table, subst, depth, inlined_count))
                .collect(),
        ),
        RawMathExpr::Div(a, b) => MathExpr::Div(
            Box::new(expand_rec(a, fn_table, subst, depth, inlined_count)),
            Box::new(expand_rec(b, fn_table, subst, depth, inlined_count)),
        ),
        RawMathExpr::Pow(u, e) => MathExpr::Pow(
            Box::new(expand_rec(u, fn_table, subst, depth, inlined_count)),
            Box::new(expand_rec(e, fn_table, subst, depth, inlined_count)),
        ),
        RawMathExpr::Exp(u) => MathExpr::Exp(Box::new(expand_rec(
            u,
            fn_table,
            subst,
            depth,
            inlined_count,
        ))),
        RawMathExpr::Ln(u) => MathExpr::Ln(Box::new(expand_rec(
            u,
            fn_table,
            subst,
            depth,
            inlined_count,
        ))),
        RawMathExpr::Call(fn_id, raw_args) => {
            let eval_args: Vec<MathExpr> = raw_args
                .iter()
                .map(|a| expand_rec(a, fn_table, subst, depth - 1, inlined_count))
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
            expand_rec(&fdef.body, fn_table, &local_subst, depth - 1, inlined_count)
        }
    }
}

fn substitute_core(expr: &MathExpr, subst: &BTreeMap<String, MathExpr>) -> MathExpr {
    match expr {
        MathExpr::Const(c) => MathExpr::Const(*c),
        MathExpr::Var(v) => subst
            .get(v)
            .cloned()
            .unwrap_or_else(|| MathExpr::Var(v.clone())),
        MathExpr::Neg(e) => MathExpr::Neg(Box::new(substitute_core(e, subst))),
        MathExpr::Add(xs) => MathExpr::Add(xs.iter().map(|x| substitute_core(x, subst)).collect()),
        MathExpr::Sub(a, b) => MathExpr::Sub(
            Box::new(substitute_core(a, subst)),
            Box::new(substitute_core(b, subst)),
        ),
        MathExpr::Mul(xs) => MathExpr::Mul(xs.iter().map(|x| substitute_core(x, subst)).collect()),
        MathExpr::Div(a, b) => MathExpr::Div(
            Box::new(substitute_core(a, subst)),
            Box::new(substitute_core(b, subst)),
        ),
        MathExpr::Pow(u, e) => MathExpr::Pow(
            Box::new(substitute_core(u, subst)),
            Box::new(substitute_core(e, subst)),
        ),
        MathExpr::Exp(u) => MathExpr::Exp(Box::new(substitute_core(u, subst))),
        MathExpr::Ln(u) => MathExpr::Ln(Box::new(substitute_core(u, subst))),
        MathExpr::Unknown(s) => MathExpr::Unknown(s.clone()),
    }
}
