//! CellML 1.0/1.1 Parser, SI Dimensional Auditor & Formal Picard-Lindelöf ODE Certifier
//! for Cardiac Electrophysiology & Computational Neuroscience (Hodgkin-Huxley, Noble, FitzHugh-Nagumo).
//!
//! Strictly enforces Organon invariants:
//!   - Exact rational parsing of `<cn>` and `initial_value` via `organon_ir::parse_decimal_exact` (zero `f64` drift)
//!   - Exact 7-axis SI dimensional consistency checking across every ODE (`d[x]/dt` vs RHS) & algebraic rule
//!   - Direct compilation of nonlinear/transcendental (`exp`, `sin`, `cos`, `div`) CellML ODEs into
//!     `organon_numerics::ExprQ` -> `.orgnc` (`CoupledExprPicardODE`) + Lean 4 `OrganonKernel.Dynamics.PicardNonlinear`.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use organon_cert::{
    verify_bundle_independent, CertExprQ, CertIntervalQ, CertPicardStep, CertificatePayload,
    OrganonBundle,
};
use organon_certgen::emit_expr_picard_trajectory_module;
use organon_ir::{parse_decimal_exact, UnitDim};
use organon_numerics::{integrate_coupled_expr_picard, ExprQ, RationalInterval};
use quick_xml::events::Event;
use quick_xml::Reader;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum CellmlError {
    #[error("CellML XML parse error: {0}")]
    Xml(String),
    #[error("CellML numeric error: {0}")]
    Numeric(String),
    #[error("CellML compilation error: {0}")]
    Compile(String),
}

/// Content MathML AST supporting exact rationals, variables, rational division & `sin`/`cos`/`exp`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CellmlExpr {
    Const(BigRational, String),
    Var(String),
    Add(Vec<CellmlExpr>),
    Sub(Box<CellmlExpr>, Box<CellmlExpr>),
    Neg(Box<CellmlExpr>),
    Mul(Vec<CellmlExpr>),
    Div(Box<CellmlExpr>, Box<CellmlExpr>),
    Pow(Box<CellmlExpr>, u32),
    Sin(Box<CellmlExpr>),
    Cos(Box<CellmlExpr>),
    Exp(Box<CellmlExpr>),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlVariable {
    pub name: String,
    pub units: String,
    pub initial_value: Option<BigRational>,
    pub initial_value_str: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlOde {
    pub state_var: String,
    pub indep_var: String,
    pub rhs: CellmlExpr,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlAlgebraic {
    pub lhs_var: String,
    pub rhs: CellmlExpr,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlModel {
    pub name: String,
    pub units: BTreeMap<String, UnitDim>,
    pub variables: BTreeMap<String, CellmlVariable>,
    pub odes: Vec<CellmlOde>,
    pub algebraic: Vec<CellmlAlgebraic>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlDimDiagnostic {
    pub equation_lhs: String,
    pub expected_dim: UnitDim,
    pub actual_dim: UnitDim,
    pub message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CellmlCertificationResult {
    pub model_name: String,
    pub state_variables: Vec<String>,
    pub algebraic_rules_inlined: usize,
    pub dimensional_diagnostics: Vec<CellmlDimDiagnostic>,
    pub steps_certified: usize,
    pub bundle: OrganonBundle,
    pub lean_source: String,
}

fn cellml_prefix_exp10(prefix: &str) -> i16 {
    match prefix {
        "yotta" => 24,
        "zetta" => 21,
        "exa" => 18,
        "peta" => 15,
        "tera" => 12,
        "giga" => 9,
        "mega" => 6,
        "kilo" => 3,
        "hecto" => 2,
        "deka" | "deca" => 1,
        "deci" => -1,
        "centi" => -2,
        "milli" => -3,
        "micro" => -6,
        "nano" => -9,
        "pico" => -12,
        "femto" => -15,
        "atto" => -18,
        _ => prefix.parse::<i16>().unwrap_or(0),
    }
}

/// Resolve built-in CellML / SI unit name (including electrical units for electrophysiology).
pub fn resolve_builtin_cellml_unit(name: &str) -> Option<UnitDim> {
    if let Some(d) = UnitDim::from_sbml_kind(name, 0) {
        return Some(d);
    }
    match name {
        "dimensionless" => Some(UnitDim::DIMENSIONLESS),
        "second" => Some(UnitDim {
            t: 1,
            ..UnitDim::DIMENSIONLESS
        }),
        "metre" | "meter" => Some(UnitDim {
            l: 1,
            ..UnitDim::DIMENSIONLESS
        }),
        "volt" => Some(UnitDim {
            l: 2,
            m: 1,
            t: -3,
            i: -1,
            ..UnitDim::DIMENSIONLESS
        }),
        "ampere" => Some(UnitDim {
            i: 1,
            ..UnitDim::DIMENSIONLESS
        }),
        "farad" => Some(UnitDim {
            l: -2,
            m: -1,
            t: 4,
            i: 2,
            ..UnitDim::DIMENSIONLESS
        }),
        "siemens" => Some(UnitDim {
            l: -2,
            m: -1,
            t: 3,
            i: 2,
            ..UnitDim::DIMENSIONLESS
        }),
        "ohm" => Some(UnitDim {
            l: 2,
            m: 1,
            t: -3,
            i: -2,
            ..UnitDim::DIMENSIONLESS
        }),
        "coulomb" => Some(UnitDim {
            t: 1,
            i: 1,
            ..UnitDim::DIMENSIONLESS
        }),
        "joule" => Some(UnitDim {
            l: 2,
            m: 1,
            t: -2,
            ..UnitDim::DIMENSIONLESS
        }),
        _ => None,
    }
}

fn local_name(raw: &[u8]) -> String {
    let s = String::from_utf8_lossy(raw);
    s.rsplit(':').next().unwrap_or(&s).to_string()
}

fn attr_str(e: &quick_xml::events::BytesStart<'_>, key: &str) -> Option<String> {
    for a in e.attributes().flatten() {
        if local_name(a.key.as_ref()) == key {
            return Some(String::from_utf8_lossy(&a.value).trim().to_string());
        }
    }
    None
}

#[derive(Debug, Clone)]
enum MathFrame {
    Apply {
        op: Option<String>,
        args: Vec<RawNode>,
    },
    Bvar {
        var: Option<String>,
        degree: Option<i64>,
    },
    Degree {
        val: Option<i64>,
    },
    Leaf {
        tag: String,
        cn_type: Option<String>,
        parts: Vec<String>,
    },
}

#[derive(Debug, Clone)]
enum RawNode {
    Expr(CellmlExpr),
    Diff { var: String, bvar: String },
    Eq { lhs: Box<RawNode>, rhs: CellmlExpr },
    Bvar { var: String, degree: Option<i64> },
    Degree(i64),
}

fn build_apply_node(op: &str, args: Vec<RawNode>) -> Result<RawNode, CellmlError> {
    match op {
        "eq" => {
            if args.len() != 2 {
                return Err(CellmlError::Xml(format!(
                    "<eq/> expects 2 args, got {}",
                    args.len()
                )));
            }
            let mut it = args.into_iter();
            let lhs = it.next().ok_or_else(|| CellmlError::Xml("eq lhs".into()))?;
            let rhs_raw = it.next().ok_or_else(|| CellmlError::Xml("eq rhs".into()))?;
            let RawNode::Expr(rhs) = rhs_raw else {
                return Err(CellmlError::Xml("eq rhs must be expression".into()));
            };
            Ok(RawNode::Eq {
                lhs: Box::new(lhs),
                rhs,
            })
        }
        "diff" => {
            let mut bvar = "time".to_string();
            let mut target = None;
            for a in args {
                match a {
                    RawNode::Bvar { var, degree } => {
                        if let Some(deg) = degree {
                            if deg != 1 {
                                return Err(CellmlError::Xml(format!(
                                    "Unsupported higher-order ODE derivative degree={}; only first-order ODEs (degree=1) are supported",
                                    deg
                                )));
                            }
                        }
                        bvar = var;
                    }
                    RawNode::Expr(CellmlExpr::Var(v)) => target = Some(v),
                    _ => {}
                }
            }
            let var =
                target.ok_or_else(|| CellmlError::Xml("<diff/> missing target <ci>".into()))?;
            Ok(RawNode::Diff { var, bvar })
        }
        "plus" => {
            let exprs = extract_exprs(args)?;
            Ok(RawNode::Expr(CellmlExpr::Add(exprs)))
        }
        "minus" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() == 1 {
                Ok(RawNode::Expr(CellmlExpr::Neg(Box::new(exprs.remove(0)))))
            } else if exprs.len() == 2 {
                let b = exprs.remove(1);
                let a = exprs.remove(0);
                Ok(RawNode::Expr(CellmlExpr::Sub(Box::new(a), Box::new(b))))
            } else {
                Err(CellmlError::Xml(format!(
                    "<minus/> expects 1 or 2 args, got {}",
                    exprs.len()
                )))
            }
        }
        "times" => {
            let exprs = extract_exprs(args)?;
            Ok(RawNode::Expr(CellmlExpr::Mul(exprs)))
        }
        "divide" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() != 2 {
                return Err(CellmlError::Xml("<divide/> expects 2 args".into()));
            }
            let b = exprs.remove(1);
            let a = exprs.remove(0);
            Ok(RawNode::Expr(CellmlExpr::Div(Box::new(a), Box::new(b))))
        }
        "power" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() != 2 {
                return Err(CellmlError::Xml("<power/> expects 2 args".into()));
            }
            let exp_e = exprs.remove(1);
            let base = exprs.remove(0);
            let exp_u32 = match exp_e {
                CellmlExpr::Const(q, _)
                    if q.is_integer() && !q.numer().sign().eq(&num_bigint::Sign::Minus) =>
                {
                    u32::try_from(q.numer())
                        .map_err(|_| CellmlError::Xml("power exp too large".into()))?
                }
                _ => {
                    return Err(CellmlError::Xml(
                        "CellML power requires non-negative integer exponent".into(),
                    ))
                }
            };
            Ok(RawNode::Expr(CellmlExpr::Pow(Box::new(base), exp_u32)))
        }
        "sin" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() != 1 {
                return Err(CellmlError::Xml("<sin/> expects 1 arg".into()));
            }
            Ok(RawNode::Expr(CellmlExpr::Sin(Box::new(exprs.remove(0)))))
        }
        "cos" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() != 1 {
                return Err(CellmlError::Xml("<cos/> expects 1 arg".into()));
            }
            Ok(RawNode::Expr(CellmlExpr::Cos(Box::new(exprs.remove(0)))))
        }
        "exp" => {
            let mut exprs = extract_exprs(args)?;
            if exprs.len() != 1 {
                return Err(CellmlError::Xml("<exp/> expects 1 arg".into()));
            }
            Ok(RawNode::Expr(CellmlExpr::Exp(Box::new(exprs.remove(0)))))
        }
        other => Err(CellmlError::Xml(format!(
            "Unsupported CellML MathML operator: <{}/>",
            other
        ))),
    }
}

fn extract_exprs(nodes: Vec<RawNode>) -> Result<Vec<CellmlExpr>, CellmlError> {
    let mut out = Vec::with_capacity(nodes.len());
    for n in nodes {
        match n {
            RawNode::Expr(e) => out.push(e),
            _ => {
                return Err(CellmlError::Xml(
                    "Expected MathML expression argument".into(),
                ))
            }
        }
    }
    Ok(out)
}

/// Parse a CellML 1.0/1.1 XML document into an exact `CellmlModel`.
pub fn parse_cellml(xml: &str) -> Result<CellmlModel, CellmlError> {
    let mut reader = Reader::from_str(xml);
    reader.config_mut().trim_text(true);
    let mut buf = Vec::new();

    let mut model_name = "cellml_model".to_string();
    let mut units: BTreeMap<String, UnitDim> = BTreeMap::new();
    let mut variables: BTreeMap<String, CellmlVariable> = BTreeMap::new();
    let mut odes: Vec<CellmlOde> = Vec::new();
    let mut algebraic: Vec<CellmlAlgebraic> = Vec::new();

    let mut cur_units_name: Option<String> = None;
    let mut cur_units_dim = UnitDim::DIMENSIONLESS;
    let mut in_math = false;
    let mut math_stack: Vec<MathFrame> = Vec::new();

    let push_node = |stack: &mut Vec<MathFrame>,
                     node: RawNode,
                     odes: &mut Vec<CellmlOde>,
                     algebraic: &mut Vec<CellmlAlgebraic>| {
        if let Some(top) = stack.last_mut() {
            match top {
                MathFrame::Apply { args, .. } => args.push(node),
                MathFrame::Bvar { var, degree } => match node {
                    RawNode::Expr(CellmlExpr::Var(v)) => *var = Some(v),
                    RawNode::Degree(d) => *degree = Some(d),
                    _ => {}
                },
                MathFrame::Degree { val } => {
                    if let RawNode::Expr(CellmlExpr::Const(_, s)) = node {
                        if let Ok(d) = s.trim().parse::<i64>() {
                            *val = Some(d);
                        }
                    }
                }
                MathFrame::Leaf { .. } => {}
            }
        } else if let RawNode::Eq { lhs, rhs } = node {
            match *lhs {
                RawNode::Diff { var, bvar } => odes.push(CellmlOde {
                    state_var: var,
                    indep_var: bvar,
                    rhs,
                }),
                RawNode::Expr(CellmlExpr::Var(v)) => {
                    algebraic.push(CellmlAlgebraic { lhs_var: v, rhs })
                }
                _ => {}
            }
        }
    };

    loop {
        match reader.read_event_into(&mut buf) {
            Ok(Event::Start(ref e)) => {
                let tag = local_name(e.name().as_ref());
                if !in_math {
                    match tag.as_str() {
                        "model" => {
                            if let Some(n) = attr_str(e, "name") {
                                model_name = n;
                            }
                        }
                        "units" => {
                            if let Some(n) = attr_str(e, "name") {
                                cur_units_name = Some(n);
                                cur_units_dim = UnitDim::DIMENSIONLESS;
                            }
                        }
                        "unit" => {
                            if cur_units_name.is_some() {
                                if let Some(u_ref) = attr_str(e, "units") {
                                    let base = units
                                        .get(&u_ref)
                                        .copied()
                                        .or_else(|| resolve_builtin_cellml_unit(&u_ref))
                                        .unwrap_or(UnitDim::DIMENSIONLESS);
                                    let exp: i8 = attr_str(e, "exponent")
                                        .and_then(|s| s.parse::<f64>().ok())
                                        .map(|f| f.round() as i8)
                                        .unwrap_or(1);
                                    let pref = attr_str(e, "prefix")
                                        .map(|p| cellml_prefix_exp10(&p))
                                        .unwrap_or(0);
                                    let mut factor = base;
                                    factor.scale_exp10 = factor.scale_exp10.saturating_add(pref);
                                    cur_units_dim = cur_units_dim.mul(factor.pow_i8(exp));
                                }
                            }
                        }
                        "variable" => {
                            if let Some(vname) = attr_str(e, "name") {
                                let u = attr_str(e, "units")
                                    .unwrap_or_else(|| "dimensionless".to_string());
                                let init_str = attr_str(e, "initial_value");
                                let init_val = match &init_str {
                                    Some(s) => Some(
                                        parse_decimal_exact(s)
                                            .map_err(|err| CellmlError::Numeric(err.to_string()))?,
                                    ),
                                    None => None,
                                };
                                variables.entry(vname.clone()).or_insert(CellmlVariable {
                                    name: vname,
                                    units: u,
                                    initial_value: init_val,
                                    initial_value_str: init_str,
                                });
                            }
                        }
                        "math" => {
                            in_math = true;
                            math_stack.clear();
                        }
                        _ => {}
                    }
                } else {
                    match tag.as_str() {
                        "apply" => math_stack.push(MathFrame::Apply {
                            op: None,
                            args: Vec::new(),
                        }),
                        "bvar" => math_stack.push(MathFrame::Bvar {
                            var: None,
                            degree: None,
                        }),
                        "degree" => math_stack.push(MathFrame::Degree { val: None }),
                        "ci" | "cn" => math_stack.push(MathFrame::Leaf {
                            tag,
                            cn_type: attr_str(e, "type"),
                            parts: vec![String::new()],
                        }),
                        _ => {}
                    }
                }
            }
            Ok(Event::Empty(ref e)) => {
                let tag = local_name(e.name().as_ref());
                if !in_math {
                    match tag.as_str() {
                        "unit" => {
                            if cur_units_name.is_some() {
                                if let Some(u_ref) = attr_str(e, "units") {
                                    let base = units
                                        .get(&u_ref)
                                        .copied()
                                        .or_else(|| resolve_builtin_cellml_unit(&u_ref))
                                        .unwrap_or(UnitDim::DIMENSIONLESS);
                                    let exp: i8 = attr_str(e, "exponent")
                                        .and_then(|s| s.parse::<f64>().ok())
                                        .map(|f| f.round() as i8)
                                        .unwrap_or(1);
                                    let pref = attr_str(e, "prefix")
                                        .map(|p| cellml_prefix_exp10(&p))
                                        .unwrap_or(0);
                                    let mut factor = base;
                                    factor.scale_exp10 = factor.scale_exp10.saturating_add(pref);
                                    cur_units_dim = cur_units_dim.mul(factor.pow_i8(exp));
                                }
                            }
                        }
                        "variable" => {
                            if let Some(vname) = attr_str(e, "name") {
                                let u = attr_str(e, "units")
                                    .unwrap_or_else(|| "dimensionless".to_string());
                                let init_str = attr_str(e, "initial_value");
                                let init_val = match &init_str {
                                    Some(s) => Some(
                                        parse_decimal_exact(s)
                                            .map_err(|err| CellmlError::Numeric(err.to_string()))?,
                                    ),
                                    None => None,
                                };
                                variables.entry(vname.clone()).or_insert(CellmlVariable {
                                    name: vname,
                                    units: u,
                                    initial_value: init_val,
                                    initial_value_str: init_str,
                                });
                            }
                        }
                        _ => {}
                    }
                } else if tag == "sep" {
                    if let Some(MathFrame::Leaf { parts, .. }) = math_stack.last_mut() {
                        parts.push(String::new());
                    }
                } else if let Some(MathFrame::Apply { op, .. }) = math_stack.last_mut() {
                    if op.is_none() {
                        *op = Some(tag);
                    }
                }
            }
            Ok(Event::Text(ref e)) => {
                if in_math {
                    if let Some(MathFrame::Leaf { parts, .. }) = math_stack.last_mut() {
                        let txt = e.unescape().unwrap_or_default();
                        if parts.is_empty() {
                            parts.push(String::new());
                        }
                        if let Some(last) = parts.last_mut() {
                            last.push_str(&txt);
                        }
                    }
                }
            }
            Ok(Event::End(ref e)) => {
                let tag = local_name(e.name().as_ref());
                if !in_math {
                    if tag == "units" {
                        if let Some(un) = cur_units_name.take() {
                            units.insert(un, cur_units_dim);
                        }
                    }
                } else if tag == "math" {
                    in_math = false;
                    math_stack.clear();
                } else if matches!(tag.as_str(), "apply" | "bvar" | "degree" | "ci" | "cn") {
                    if let Some(frame) = math_stack.pop() {
                        let node = match frame {
                            MathFrame::Leaf {
                                tag: lt,
                                cn_type,
                                parts,
                            } => {
                                if lt == "ci" {
                                    RawNode::Expr(CellmlExpr::Var(
                                        parts.join("").trim().to_string(),
                                    ))
                                } else {
                                    let combined = match cn_type.as_deref() {
                                        Some("e-notation") if parts.len() == 2 => {
                                            format!("{}e{}", parts[0].trim(), parts[1].trim())
                                        }
                                        Some("rational") if parts.len() == 2 => {
                                            format!("{}/{}", parts[0].trim(), parts[1].trim())
                                        }
                                        _ => parts.join("").trim().to_string(),
                                    };
                                    let q = parse_decimal_exact(&combined)
                                        .map_err(|err| CellmlError::Numeric(err.to_string()))?;
                                    RawNode::Expr(CellmlExpr::Const(q, combined))
                                }
                            }
                            MathFrame::Bvar { var, degree } => RawNode::Bvar {
                                var: var.unwrap_or_else(|| "time".to_string()),
                                degree,
                            },
                            MathFrame::Degree { val } => RawNode::Degree(val.unwrap_or(1)),
                            MathFrame::Apply { op, args } => {
                                let op_name = op.ok_or_else(|| {
                                    CellmlError::Xml("<apply> missing operator".into())
                                })?;
                                build_apply_node(&op_name, args)?
                            }
                        };
                        push_node(&mut math_stack, node, &mut odes, &mut algebraic);
                    }
                }
            }
            Ok(Event::Eof) => break,
            Err(e) => return Err(CellmlError::Xml(e.to_string())),
            _ => {}
        }
        buf.clear();
    }

    Ok(CellmlModel {
        name: model_name,
        units,
        variables,
        odes,
        algebraic,
    })
}

fn resolve_var_dim(model: &CellmlModel, var_name: &str) -> Option<UnitDim> {
    let v = model.variables.get(var_name)?;
    model
        .units
        .get(&v.units)
        .copied()
        .or_else(|| resolve_builtin_cellml_unit(&v.units))
}

fn infer_expr_dim(model: &CellmlModel, expr: &CellmlExpr) -> Result<Option<UnitDim>, String> {
    match expr {
        CellmlExpr::Const(_, _) => Ok(None), // dimensionless or unit-polymorphic literal
        CellmlExpr::Var(v) => Ok(resolve_var_dim(model, v)),
        CellmlExpr::Neg(a) => infer_expr_dim(model, a),
        CellmlExpr::Add(xs) => {
            let mut common: Option<UnitDim> = None;
            for x in xs {
                if let Some(d) = infer_expr_dim(model, x)? {
                    if let Some(c) = common {
                        if !c.same_physical_dim(&d) {
                            return Err(format!(
                                "Addition of incompatible SI dimensions: {:?} vs {:?}",
                                c, d
                            ));
                        }
                        if c.scale_exp10 != d.scale_exp10 {
                            return Err(format!(
                                "SCALE_MISMATCH in addition: 10^{} vs 10^{} ({:?} vs {:?})",
                                c.scale_exp10, d.scale_exp10, c, d
                            ));
                        }
                    } else {
                        common = Some(d);
                    }
                }
            }
            Ok(common)
        }
        CellmlExpr::Sub(a, b) => {
            let da = infer_expr_dim(model, a)?;
            let db = infer_expr_dim(model, b)?;
            match (da, db) {
                (Some(x), Some(y)) if !x.same_physical_dim(&y) => Err(format!(
                    "Subtraction of incompatible SI dimensions: {:?} vs {:?}",
                    x, y
                )),
                (Some(x), Some(y)) if x.scale_exp10 != y.scale_exp10 => Err(format!(
                    "SCALE_MISMATCH in subtraction: 10^{} vs 10^{} ({:?} vs {:?})",
                    x.scale_exp10, y.scale_exp10, x, y
                )),
                (Some(x), _) | (_, Some(x)) => Ok(Some(x)),
                (None, None) => Ok(None),
            }
        }
        CellmlExpr::Mul(xs) => {
            let mut acc = UnitDim::DIMENSIONLESS;
            let mut any = false;
            for x in xs {
                if let Some(d) = infer_expr_dim(model, x)? {
                    acc = acc.mul(d);
                    any = true;
                }
            }
            Ok(if any { Some(acc) } else { None })
        }
        CellmlExpr::Div(a, b) => {
            let da = infer_expr_dim(model, a)?;
            let db = infer_expr_dim(model, b)?;
            match (da, db) {
                (None, None) => Ok(None),
                (x, y) => Ok(Some(
                    x.unwrap_or(UnitDim::DIMENSIONLESS)
                        .div(y.unwrap_or(UnitDim::DIMENSIONLESS)),
                )),
            }
        }
        CellmlExpr::Pow(a, e) => {
            let exp_i8 = i8::try_from(*e)
                .map_err(|_| format!("Power exponent {} exceeds i8 range for SI dimension", e))?;
            Ok(infer_expr_dim(model, a)?.map(|d| d.pow_i8(exp_i8)))
        }
        CellmlExpr::Sin(a) | CellmlExpr::Cos(a) | CellmlExpr::Exp(a) => {
            if let Some(d) = infer_expr_dim(model, a)? {
                if !d.is_dimensionless() {
                    return Err(format!(
                        "Transcendental function argument must be dimensionless, got {:?}",
                        d
                    ));
                }
            }
            Ok(Some(UnitDim::DIMENSIONLESS))
        }
    }
}

/// Audit exact 7-axis SI dimensional consistency across ALL ODEs and algebraic equations in a CellML model.
pub fn audit_cellml_dimensions(model: &CellmlModel) -> Vec<CellmlDimDiagnostic> {
    let mut diags = Vec::new();
    for ode in &model.odes {
        let Some(state_dim) = resolve_var_dim(model, &ode.state_var) else {
            continue;
        };
        let time_dim = resolve_var_dim(model, &ode.indep_var).unwrap_or(UnitDim {
            t: 1,
            ..UnitDim::DIMENSIONLESS
        });
        let expected = state_dim.div(time_dim);
        match infer_expr_dim(model, &ode.rhs) {
            Ok(Some(actual)) => {
                if !expected.same_physical_dim(&actual) {
                    diags.push(CellmlDimDiagnostic {
                        equation_lhs: format!("d({})/d({})", ode.state_var, ode.indep_var),
                        expected_dim: expected,
                        actual_dim: actual,
                        message: format!(
                            "SI dimension mismatch in d({})/d({}): expected {:?}, got {:?}",
                            ode.state_var, ode.indep_var, expected, actual
                        ),
                    });
                }
            }
            Err(msg) => diags.push(CellmlDimDiagnostic {
                equation_lhs: format!("d({})/d({})", ode.state_var, ode.indep_var),
                expected_dim: expected,
                actual_dim: UnitDim::DIMENSIONLESS,
                message: msg,
            }),
            Ok(None) => {}
        }
    }
    for alg in &model.algebraic {
        let Some(expected) = resolve_var_dim(model, &alg.lhs_var) else {
            continue;
        };
        match infer_expr_dim(model, &alg.rhs) {
            Ok(Some(actual)) => {
                if !expected.same_physical_dim(&actual) {
                    diags.push(CellmlDimDiagnostic {
                        equation_lhs: alg.lhs_var.clone(),
                        expected_dim: expected,
                        actual_dim: actual,
                        message: format!(
                            "SI dimension mismatch in {}: expected {:?}, got {:?}",
                            alg.lhs_var, expected, actual
                        ),
                    });
                }
            }
            Err(msg) => diags.push(CellmlDimDiagnostic {
                equation_lhs: alg.lhs_var.clone(),
                expected_dim: expected,
                actual_dim: UnitDim::DIMENSIONLESS,
                message: msg,
            }),
            Ok(None) => {}
        }
    }
    diags
}

fn expr_to_organon(
    expr: &CellmlExpr,
    state_idx: &BTreeMap<String, usize>,
    alg_map: &BTreeMap<String, &CellmlExpr>,
    consts: &BTreeMap<String, BigRational>,
    visiting: &mut BTreeSet<String>,
) -> Result<(ExprQ, CertExprQ), CellmlError> {
    match expr {
        CellmlExpr::Const(q, _) => {
            let s = format!("{}/{}", q.numer(), q.denom());
            Ok((
                ExprQ::Const { value: q.clone() },
                CertExprQ::Const { value: s },
            ))
        }
        CellmlExpr::Var(v) => {
            if let Some(&idx) = state_idx.get(v) {
                Ok((ExprQ::Var { idx }, CertExprQ::Var { idx }))
            } else if let Some(rhs) = alg_map.get(v) {
                if !visiting.insert(v.clone()) {
                    return Err(CellmlError::Compile(format!(
                        "Cyclic algebraic definition on `{}`",
                        v
                    )));
                }
                let res = expr_to_organon(rhs, state_idx, alg_map, consts, visiting)?;
                visiting.remove(v);
                Ok(res)
            } else if let Some(q) = consts.get(v) {
                let s = format!("{}/{}", q.numer(), q.denom());
                Ok((
                    ExprQ::Const { value: q.clone() },
                    CertExprQ::Const { value: s },
                ))
            } else {
                Err(CellmlError::Compile(format!(
                    "Unresolved CellML variable `{}` (no initial_value or algebraic definition)",
                    v
                )))
            }
        }
        CellmlExpr::Neg(a) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Sub {
                    a: Box::new(ExprQ::Const {
                        value: BigRational::zero(),
                    }),
                    b: Box::new(ea),
                },
                CertExprQ::Sub {
                    a: Box::new(CertExprQ::Const {
                        value: "0".to_string(),
                    }),
                    b: Box::new(ca),
                },
            ))
        }
        CellmlExpr::Add(xs) => {
            if xs.is_empty() {
                return Ok((
                    ExprQ::Const {
                        value: BigRational::zero(),
                    },
                    CertExprQ::Const {
                        value: "0".to_string(),
                    },
                ));
            }
            let (mut ea, mut ca) = expr_to_organon(&xs[0], state_idx, alg_map, consts, visiting)?;
            for x in &xs[1..] {
                let (eb, cb) = expr_to_organon(x, state_idx, alg_map, consts, visiting)?;
                ea = ExprQ::Add {
                    a: Box::new(ea),
                    b: Box::new(eb),
                };
                ca = CertExprQ::Add {
                    a: Box::new(ca),
                    b: Box::new(cb),
                };
            }
            Ok((ea, ca))
        }
        CellmlExpr::Sub(a, b) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            let (eb, cb) = expr_to_organon(b, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Sub {
                    a: Box::new(ea),
                    b: Box::new(eb),
                },
                CertExprQ::Sub {
                    a: Box::new(ca),
                    b: Box::new(cb),
                },
            ))
        }
        CellmlExpr::Mul(xs) => {
            if xs.is_empty() {
                return Ok((
                    ExprQ::Const {
                        value: BigRational::from_integer(BigInt::from(1)),
                    },
                    CertExprQ::Const {
                        value: "1".to_string(),
                    },
                ));
            }
            let (mut ea, mut ca) = expr_to_organon(&xs[0], state_idx, alg_map, consts, visiting)?;
            for x in &xs[1..] {
                let (eb, cb) = expr_to_organon(x, state_idx, alg_map, consts, visiting)?;
                ea = ExprQ::Mul {
                    a: Box::new(ea),
                    b: Box::new(eb),
                };
                ca = CertExprQ::Mul {
                    a: Box::new(ca),
                    b: Box::new(cb),
                };
            }
            Ok((ea, ca))
        }
        CellmlExpr::Div(a, b) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            let (eb, cb) = expr_to_organon(b, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Div {
                    a: Box::new(ea),
                    b: Box::new(eb),
                },
                CertExprQ::Div {
                    a: Box::new(ca),
                    b: Box::new(cb),
                },
            ))
        }
        CellmlExpr::Pow(a, e) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Pow {
                    a: Box::new(ea),
                    exp: *e,
                },
                CertExprQ::Pow {
                    a: Box::new(ca),
                    exp: *e,
                },
            ))
        }
        CellmlExpr::Sin(a) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Sin { a: Box::new(ea) },
                CertExprQ::Sin { a: Box::new(ca) },
            ))
        }
        CellmlExpr::Cos(a) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Cos { a: Box::new(ea) },
                CertExprQ::Cos { a: Box::new(ca) },
            ))
        }
        CellmlExpr::Exp(a) => {
            let (ea, ca) = expr_to_organon(a, state_idx, alg_map, consts, visiting)?;
            Ok((
                ExprQ::Exp { a: Box::new(ea) },
                CertExprQ::Exp { a: Box::new(ca) },
            ))
        }
    }
}

/// Compile & formally certify a CellML ODE model via exact `ExprQ` Picard-Lindelöf interval integration,
/// producing an independently micro-checked `.orgnc` certificate AND a zero-sorry Lean 4 module.
pub fn certify_cellml_ode(
    model: &CellmlModel,
    step_h: &BigRational,
    steps: usize,
    grid_den: &BigInt,
    tcb_hash: &str,
) -> Result<CellmlCertificationResult, CellmlError> {
    let dim_diags = audit_cellml_dimensions(model);
    if model.odes.is_empty() {
        return Err(CellmlError::Compile("CellML model contains no ODEs".into()));
    }

    let mut state_vars = Vec::with_capacity(model.odes.len());
    let mut state_idx = BTreeMap::new();
    let mut y0 = Vec::with_capacity(model.odes.len());
    for (idx, ode) in model.odes.iter().enumerate() {
        state_vars.push(ode.state_var.clone());
        state_idx.insert(ode.state_var.clone(), idx);
        let init_q = model
            .variables
            .get(&ode.state_var)
            .and_then(|v| v.initial_value.clone())
            .ok_or_else(|| {
                CellmlError::Compile(format!(
                    "State variable `{}` missing initial_value",
                    ode.state_var
                ))
            })?;
        y0.push(RationalInterval::point(init_q));
    }

    let alg_map: BTreeMap<String, &CellmlExpr> = model
        .algebraic
        .iter()
        .map(|a| (a.lhs_var.clone(), &a.rhs))
        .collect();
    let consts: BTreeMap<String, BigRational> = model
        .variables
        .iter()
        .filter_map(|(k, v)| v.initial_value.clone().map(|q| (k.clone(), q)))
        .collect();

    let mut rhs_expr = Vec::with_capacity(model.odes.len());
    let mut rhs_cert = Vec::with_capacity(model.odes.len());
    for ode in &model.odes {
        let mut visiting = BTreeSet::new();
        let (e, c) = expr_to_organon(&ode.rhs, &state_idx, &alg_map, &consts, &mut visiting)?;
        rhs_expr.push(e);
        rhs_cert.push(c);
    }

    let traj = integrate_coupled_expr_picard(&rhs_expr, &y0, step_h, steps, grid_den)
        .map_err(CellmlError::Compile)?;

    let fmt_iv = |iv: &RationalInterval| CertIntervalQ {
        lo: format!("{}/{}", iv.lo.numer(), iv.lo.denom()),
        hi: format!("{}/{}", iv.hi.numer(), iv.hi.denom()),
    };
    let cert_steps: Vec<CertPicardStep> = traj
        .iter()
        .map(|st| CertPicardStep {
            y_start: st.y_start.iter().map(fmt_iv).collect(),
            apriori_box: st.apriori_box.iter().map(fmt_iv).collect(),
            y_end: st.y_end.iter().map(fmt_iv).collect(),
            h: format!("{}/{}", st.h.numer(), st.h.denom()),
        })
        .collect();

    let bundle = OrganonBundle::seal(
        model.name.clone(),
        tcb_hash.to_string(),
        CertificatePayload::CoupledExprPicardODE {
            rhs: rhs_cert,
            steps: cert_steps,
        },
    );
    verify_bundle_independent(&bundle).map_err(CellmlError::Compile)?;
    let lean_source = emit_expr_picard_trajectory_module(&model.name, &rhs_expr, &traj);

    Ok(CellmlCertificationResult {
        model_name: model.name.clone(),
        state_variables: state_vars,
        algebraic_rules_inlined: model.algebraic.len(),
        dimensional_diagnostics: dim_diags,
        steps_certified: traj.len(),
        bundle,
        lean_source,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cellml_parses_audits_si_and_certifies_hodgkin_huxley_gating_with_exp() {
        // Reduced Hodgkin-Huxley voltage + n-gating model with transcendental `exp` and exact SI units:
        let xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<model name="hodgkin_huxley_reduced" xmlns="http://www.cellml.org/cellml/1.0#">
  <units name="per_second"><unit units="second" exponent="-1"/></units>
  <component name="membrane">
    <variable name="t" units="second"/>
    <variable name="V" units="dimensionless" initial_value="0.1"/>
    <variable name="n" units="dimensionless" initial_value="0.32"/>
    <variable name="alpha_n" units="per_second"/>
    <variable name="beta_n" units="per_second"/>
    <variable name="k_rate" units="per_second" initial_value="1"/>
    <math xmlns="http://www.w3.org/1998/Math/MathML">
      <apply><eq/>
        <ci>alpha_n</ci>
        <apply><times/><ci>k_rate</ci><apply><exp/><apply><minus/><ci>V</ci></apply></apply></apply>
      </apply>
      <apply><eq/>
        <ci>beta_n</ci>
        <apply><times/><cn>0.125</cn><ci>k_rate</ci><apply><exp/><apply><times/><cn>-0.25</cn><ci>V</ci></apply></apply></apply>
      </apply>
      <apply><eq/>
        <apply><diff/><bvar><ci>t</ci></bvar><ci>V</ci></apply>
        <apply><times/><ci>k_rate</ci><apply><minus/><cn>0.5</cn><apply><times/><ci>n</ci><ci>V</ci></apply></apply></apply>
      </apply>
      <apply><eq/>
        <apply><diff/><bvar><ci>t</ci></bvar><ci>n</ci></apply>
        <apply><minus/>
          <apply><times/><ci>alpha_n</ci><apply><minus/><cn>1</cn><ci>n</ci></apply></apply>
          <apply><times/><ci>beta_n</ci><ci>n</ci></apply>
        </apply>
      </apply>
    </math>
  </component>
</model>"#;

        let model = parse_cellml(xml).unwrap();
        assert_eq!(model.odes.len(), 2);
        assert_eq!(model.algebraic.len(), 2);
        let diags = audit_cellml_dimensions(&model);
        assert!(diags.is_empty(), "Unexpected SI diagnostics: {:?}", diags);

        let h = parse_decimal_exact("1/50").unwrap();
        let res = certify_cellml_ode(&model, &h, 6, &BigInt::from(10_000), "tcb_test").unwrap();
        assert_eq!(res.steps_certified, 6);
        assert!(verify_bundle_independent(&res.bundle).is_ok());
        assert!(res.lean_source.contains("ExprQ.exp"));
    }

    #[test]
    fn cellml_dimensional_auditor_catches_unit_mismatch_and_transcendental_non_dimensionless() {
        // Buggy cardiac ODE: dV/dt (volt/second) set equal to V (volt) without rate constant (missing 1/s)!
        let bad_xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<model name="unit_bug_cardiac" xmlns="http://www.cellml.org/cellml/1.0#">
  <component name="membrane">
    <variable name="t" units="second"/>
    <variable name="V" units="volt" initial_value="0.05"/>
    <math xmlns="http://www.w3.org/1998/Math/MathML">
      <apply><eq/>
        <apply><diff/><bvar><ci>t</ci></bvar><ci>V</ci></apply>
        <apply><exp/><ci>V</ci></apply>
      </apply>
    </math>
  </component>
</model>"#;
        let model = parse_cellml(bad_xml).unwrap();
        let diags = audit_cellml_dimensions(&model);
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("dimensionless"));

        // Buggy SI addition: adding volt + second MUST be rejected by infer_expr_dim!
        let bad_add_xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<model name="unit_add_bug" xmlns="http://www.cellml.org/cellml/1.0#">
  <component name="membrane">
    <variable name="t" units="second"/>
    <variable name="V" units="volt" initial_value="0.05"/>
    <math xmlns="http://www.w3.org/1998/Math/MathML">
      <apply><eq/>
        <apply><diff/><bvar><ci>t</ci></bvar><ci>V</ci></apply>
        <apply><plus/><ci>V</ci><ci>t</ci></apply>
      </apply>
    </math>
  </component>
</model>"#;
        let model2 = parse_cellml(bad_add_xml).unwrap();
        let diags2 = audit_cellml_dimensions(&model2);
        assert_eq!(diags2.len(), 1);
        assert!(
            diags2[0].message.contains("incompatible SI dimensions"),
            "Expected incompatible SI addition diagnostic, got: {:?}",
            diags2
        );
    }
}
