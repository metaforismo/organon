//! Defensive SBML Level 2 / Level 3 + Content MathML 2.0 parser:
//! - Exact decimal stoichiometry & compartment volume parsing (zero `f64` drift)
//! - `<listOfFunctionDefinitions>` β-inlining (supports nested calls with depth cap)
//! - `<listOfUnitDefinitions>` parsing into SI `UnitDim` + `10^scale`
//! - Full `<cn type="e-notation"|"rational">` with `<sep/>` support
//! - `<localParameter>` scoping and `<assignmentRule>` / `<rateRule>` extraction

pub mod fn_expand;

use fn_expand::{inline_functions, RawMathExpr, SbmlFunctionDef};
use num_traits::One;
use organon_ir::{
    parse_decimal_exact, Compartment, MathExpr, ModelRule, Reaction, ScientificModel, Species,
    SpeciesRole, StoichTerm, UnitDim,
};
use quick_xml::events::{BytesStart, Event};
use quick_xml::Reader;
use std::collections::BTreeMap;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum SbmlError {
    #[error("SBML XML error: {0}")]
    Xml(#[from] quick_xml::Error),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Section {
    Root,
    UnitDef,
    FunctionDef,
    Reactants,
    Products,
    KineticLaw,
    Rule,
}

#[derive(Debug)]
enum MathFrame {
    Root(Vec<RawMathExpr>),
    Lambda {
        params: Vec<String>,
        body: Option<RawMathExpr>,
    },
    Bvar(Option<String>),
    Apply {
        op: Option<String>,
        user_fn: Option<String>,
        expect_head: bool,
        args: Vec<RawMathExpr>,
    },
    Piecewise,
}

fn read_attrs(e: &BytesStart<'_>) -> BTreeMap<String, String> {
    let mut attrs = BTreeMap::new();
    for a in e.attributes().flatten() {
        let k = String::from_utf8_lossy(a.key.local_name().as_ref()).to_string();
        let v = a
            .unescape_value()
            .map(|c| c.into_owned())
            .unwrap_or_default();
        attrs.insert(k, v);
    }
    attrs
}

/// Parse an SBML XML document into an exact-rational `ScientificModel`.
pub fn parse_sbml(xml: &str) -> Result<ScientificModel, SbmlError> {
    let mut reader = Reader::from_str(xml);
    reader.config_mut().trim_text(true);

    let mut model = ScientificModel {
        id: "unnamed_model".to_string(),
        name: None,
        compartments: BTreeMap::new(),
        global_parameters: BTreeMap::new(),
        global_parameter_units: BTreeMap::new(),
        unit_definitions: BTreeMap::new(),
        species: Vec::new(),
        reactions: Vec::new(),
        rules: Vec::new(),
        has_rules: false,
        has_events: false,
        has_delays: false,
        has_stoichiometry_math: false,
        non_integer_stoich_warnings: Vec::new(),
        function_definitions_inlined: 0,
    };

    let mut fn_table: BTreeMap<String, SbmlFunctionDef> = BTreeMap::new();
    let mut raw_kinetic_laws: Vec<(usize, RawMathExpr)> = Vec::new();
    let mut raw_rules: Vec<(usize, RawMathExpr)> = Vec::new();

    let mut current_rxn: Option<Reaction> = None;
    let mut current_unit_def: Option<(String, UnitDim)> = None;
    let mut current_fn_id: Option<String> = None;
    let mut current_rule_idx: Option<usize> = None;

    let mut section = Section::Root;
    let mut in_math = false;
    let mut math_stack: Vec<MathFrame> = Vec::new();
    let mut active_leaf: Option<(String, Option<String>, Vec<String>)> = None;
    let mut piecewise_depth: usize = 0;
    let mut buf = Vec::new();

    loop {
        let ev = reader.read_event_into(&mut buf)?;
        match ev {
            Event::Start(ref e) => {
                let tag = String::from_utf8_lossy(e.local_name().as_ref()).to_string();
                let attrs = read_attrs(e);
                if in_math {
                    handle_math_open(
                        &tag,
                        &attrs,
                        &mut math_stack,
                        &mut active_leaf,
                        &mut piecewise_depth,
                        &mut model,
                    );
                } else {
                    handle_sbml_open(
                        &tag,
                        &attrs,
                        false,
                        &mut model,
                        &mut current_rxn,
                        &mut current_unit_def,
                        &mut current_fn_id,
                        &mut current_rule_idx,
                        &mut section,
                        &mut in_math,
                        &mut math_stack,
                    );
                }
            }
            Event::Empty(ref e) => {
                let tag = String::from_utf8_lossy(e.local_name().as_ref()).to_string();
                let attrs = read_attrs(e);
                if in_math {
                    handle_math_empty(
                        &tag,
                        &attrs,
                        &mut math_stack,
                        &mut active_leaf,
                        piecewise_depth,
                        &mut model,
                    );
                } else {
                    handle_sbml_open(
                        &tag,
                        &attrs,
                        true,
                        &mut model,
                        &mut current_rxn,
                        &mut current_unit_def,
                        &mut current_fn_id,
                        &mut current_rule_idx,
                        &mut section,
                        &mut in_math,
                        &mut math_stack,
                    );
                }
            }
            Event::Text(ref e) => {
                if in_math && piecewise_depth == 0 {
                    if let Some((_, _, ref mut parts)) = active_leaf {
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
            Event::End(ref e) => {
                let tag = String::from_utf8_lossy(e.local_name().as_ref()).to_string();
                if in_math {
                    if tag == "piecewise" {
                        if piecewise_depth > 0 {
                            piecewise_depth -= 1;
                            if piecewise_depth == 0
                                && matches!(math_stack.last(), Some(MathFrame::Piecewise))
                            {
                                math_stack.pop();
                                push_raw_expr(
                                    &mut math_stack,
                                    RawMathExpr::Core(MathExpr::Unknown("piecewise".to_string())),
                                );
                            }
                        }
                    } else if piecewise_depth > 0 {
                        // Ignore inner MathML end tags while inside <piecewise> so </apply>
                        // NEVER pops the enclosing MathFrame::Piecewise!
                    } else {
                        match tag.as_str() {
                            "ci" | "cn" => {
                                if let Some((leaf_tag, cn_type, parts)) = active_leaf.take() {
                                    finish_leaf(
                                        &leaf_tag,
                                        cn_type.as_deref(),
                                        &parts,
                                        &mut math_stack,
                                    );
                                }
                            }
                            "bvar" => {
                                if matches!(math_stack.last(), Some(MathFrame::Bvar(_))) {
                                    if let Some(MathFrame::Bvar(Some(param))) = math_stack.pop() {
                                        if let Some(MathFrame::Lambda { params, .. }) =
                                            math_stack.last_mut()
                                        {
                                            params.push(param);
                                        }
                                    }
                                }
                            }
                            "lambda" => {
                                if matches!(math_stack.last(), Some(MathFrame::Lambda { .. })) {
                                    if let Some(MathFrame::Lambda { params, body }) =
                                        math_stack.pop()
                                    {
                                        if let (Some(fn_id), Some(body_expr)) =
                                            (current_fn_id.clone(), body)
                                        {
                                            fn_table.insert(
                                                fn_id.clone(),
                                                SbmlFunctionDef {
                                                    id: fn_id,
                                                    params,
                                                    body: body_expr,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                            "apply" => {
                                if matches!(math_stack.last(), Some(MathFrame::Apply { .. })) {
                                    if let Some(MathFrame::Apply {
                                        op, user_fn, args, ..
                                    }) = math_stack.pop()
                                    {
                                        let built = build_raw_apply(op.as_deref(), user_fn, args);
                                        push_raw_expr(&mut math_stack, built);
                                    }
                                }
                            }
                            "math" => {
                                in_math = false;
                                piecewise_depth = 0;
                                if let Some(MathFrame::Root(mut exprs)) = math_stack.pop() {
                                    if let Some(expr) = exprs.pop() {
                                        match section {
                                            Section::KineticLaw => {
                                                if current_rxn.is_some() {
                                                    let rxn_idx = model.reactions.len();
                                                    raw_kinetic_laws.push((rxn_idx, expr));
                                                }
                                            }
                                            Section::Rule => {
                                                if let Some(ridx) = current_rule_idx {
                                                    raw_rules.push((ridx, expr));
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                } else {
                    match tag.as_str() {
                        "unitDefinition" => {
                            if let Some((uid, dim)) = current_unit_def.take() {
                                model.unit_definitions.insert(uid, dim);
                            }
                            section = Section::Root;
                        }
                        "functionDefinition" => {
                            current_fn_id = None;
                            section = Section::Root;
                        }
                        "assignmentRule" | "rateRule" | "algebraicRule" => {
                            current_rule_idx = None;
                            section = Section::Root;
                        }
                        "listOfReactants" | "listOfProducts" | "kineticLaw" => {
                            section = Section::Root;
                        }
                        "reaction" => {
                            if let Some(rxn) = current_rxn.take() {
                                model.reactions.push(rxn);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Event::Eof => break,
            _ => {}
        }
        buf.clear();
    }

    // β-inline all `<functionDefinition>` calls into kinetic laws & rules (max depth 16)
    let mut total_inlined = 0usize;
    for (rxn_idx, raw) in raw_kinetic_laws {
        if let Some(rxn) = model.reactions.get_mut(rxn_idx) {
            let (expr, cnt) = inline_functions(&raw, &fn_table, 16);
            rxn.kinetic_law = Some(expr);
            total_inlined += cnt;
        }
    }
    for (rule_idx, raw) in raw_rules {
        if let Some(rule) = model.rules.get_mut(rule_idx) {
            let (expr, cnt) = inline_functions(&raw, &fn_table, 16);
            rule.math = Some(expr);
            total_inlined += cnt;
        }
    }
    model.function_definitions_inlined = total_inlined;

    Ok(model)
}

#[allow(clippy::too_many_arguments)]
fn handle_sbml_open(
    tag: &str,
    attrs: &BTreeMap<String, String>,
    is_empty: bool,
    model: &mut ScientificModel,
    current_rxn: &mut Option<Reaction>,
    current_unit_def: &mut Option<(String, UnitDim)>,
    current_fn_id: &mut Option<String>,
    current_rule_idx: &mut Option<usize>,
    section: &mut Section,
    in_math: &mut bool,
    math_stack: &mut Vec<MathFrame>,
) {
    match tag {
        "model" => {
            if let Some(id) = attrs.get("id").or_else(|| attrs.get("name")) {
                model.id = id.clone();
            }
            model.name = attrs.get("name").cloned();
        }
        "unitDefinition" => {
            if let Some(id) = attrs.get("id") {
                if !is_empty {
                    *current_unit_def = Some((id.clone(), UnitDim::DIMENSIONLESS));
                    *section = Section::UnitDef;
                }
            }
        }
        "unit" if *section == Section::UnitDef => {
            if let (Some((_, ref mut acc)), Some(kind)) =
                (current_unit_def.as_mut(), attrs.get("kind"))
            {
                let scale: i16 = attrs
                    .get("scale")
                    .and_then(|v| v.parse::<i16>().ok())
                    .unwrap_or(0);
                let exp: i8 = attrs
                    .get("exponent")
                    .and_then(|v| v.parse::<f64>().ok())
                    .map(|f| f.round() as i8)
                    .unwrap_or(1);
                if let Some(u_dim) = UnitDim::from_sbml_kind(kind, scale) {
                    *acc = acc.mul(u_dim.pow_i8(exp));
                }
            }
        }
        "functionDefinition" => {
            if let Some(id) = attrs.get("id") {
                if !is_empty {
                    *current_fn_id = Some(id.clone());
                    *section = Section::FunctionDef;
                }
            }
        }
        "compartment" => {
            if let Some(id) = attrs.get("id") {
                let size_q = attrs
                    .get("size")
                    .or_else(|| attrs.get("volume"))
                    .and_then(|v| parse_decimal_exact(v).ok())
                    .unwrap_or_else(num_rational::BigRational::one);
                model.compartments.insert(
                    id.clone(),
                    Compartment {
                        id: id.clone(),
                        size: size_q,
                        constant: attrs.get("constant").map(|v| v != "false").unwrap_or(true),
                        units: attrs.get("units").cloned(),
                    },
                );
            }
        }
        "parameter" | "localParameter" => {
            if let Some(id) = attrs.get("id") {
                let val_opt = attrs.get("value").and_then(|v| v.parse::<f64>().ok());
                let units_opt = attrs.get("units").cloned();
                if *section == Section::KineticLaw {
                    if let Some(rxn) = current_rxn.as_mut() {
                        if let Some(val) = val_opt {
                            rxn.local_parameters.insert(id.clone(), val);
                        }
                        if let Some(u) = units_opt {
                            rxn.local_parameter_units.insert(id.clone(), u);
                        }
                    }
                } else {
                    if let Some(val) = val_opt {
                        model.global_parameters.insert(id.clone(), val);
                    }
                    if let Some(u) = units_opt {
                        model.global_parameter_units.insert(id.clone(), u);
                    }
                }
            }
        }
        "species" => {
            if let Some(id) = attrs.get("id") {
                let bc = attrs
                    .get("boundaryCondition")
                    .map(|v| v == "true")
                    .unwrap_or(false);
                let cst = attrs.get("constant").map(|v| v == "true").unwrap_or(false);
                let substance_only = attrs
                    .get("hasOnlySubstanceUnits")
                    .map(|v| v == "true")
                    .unwrap_or(false);
                let initial_value = attrs
                    .get("initialConcentration")
                    .or_else(|| attrs.get("initialAmount"))
                    .and_then(|v| parse_decimal_exact(v).ok());
                model.species.push(Species {
                    id: id.clone(),
                    name: attrs.get("name").cloned(),
                    compartment: attrs
                        .get("compartment")
                        .cloned()
                        .unwrap_or_else(|| "default".to_string()),
                    role: if bc || cst {
                        SpeciesRole::BoundaryClamped
                    } else {
                        SpeciesRole::Dynamic
                    },
                    has_only_substance_units: substance_only,
                    initial_value,
                    substance_units: attrs.get("substanceUnits").cloned(),
                    sbo_term: attrs.get("sboTerm").cloned(),
                });
            }
        }
        "reaction" => {
            let rxn = Reaction {
                id: attrs
                    .get("id")
                    .cloned()
                    .unwrap_or_else(|| format!("rxn_{}", model.reactions.len())),
                reversible: attrs
                    .get("reversible")
                    .map(|v| v != "false")
                    .unwrap_or(true),
                reactants: Vec::new(),
                products: Vec::new(),
                kinetic_law: None,
                local_parameters: BTreeMap::new(),
                local_parameter_units: BTreeMap::new(),
            };
            if is_empty {
                model.reactions.push(rxn);
            } else {
                *current_rxn = Some(rxn);
            }
        }
        "listOfReactants" if !is_empty => *section = Section::Reactants,
        "listOfProducts" if !is_empty => *section = Section::Products,
        "kineticLaw" if !is_empty => *section = Section::KineticLaw,
        "speciesReference" => {
            if let (Some(rxn), Some(sp)) = (current_rxn.as_mut(), attrs.get("species")) {
                let stoich_q = attrs
                    .get("stoichiometry")
                    .and_then(|v| parse_decimal_exact(v).ok())
                    .unwrap_or_else(num_rational::BigRational::one);
                if !stoich_q.denom().is_one() {
                    model
                        .non_integer_stoich_warnings
                        .push(format!("{}:{} stoich={}", rxn.id, sp, stoich_q));
                }
                let term = StoichTerm {
                    species_id: sp.clone(),
                    stoichiometry: stoich_q,
                };
                match *section {
                    Section::Reactants => rxn.reactants.push(term),
                    Section::Products => rxn.products.push(term),
                    _ => {}
                }
            }
        }
        "stoichiometryMath" => model.has_stoichiometry_math = true,
        "assignmentRule" | "rateRule" | "algebraicRule" => {
            model.has_rules = true;
            let var = attrs
                .get("variable")
                .cloned()
                .unwrap_or_else(|| "algebraic".to_string());
            let idx = model.rules.len();
            model.rules.push(ModelRule {
                kind: tag.to_string(),
                variable: var,
                math: None,
            });
            if !is_empty {
                *current_rule_idx = Some(idx);
                *section = Section::Rule;
            }
        }
        "event" => model.has_events = true,
        "math" if !is_empty => {
            *in_math = true;
            math_stack.push(MathFrame::Root(Vec::new()));
        }
        _ => {}
    }
}

fn handle_math_open(
    tag: &str,
    attrs: &BTreeMap<String, String>,
    stack: &mut Vec<MathFrame>,
    active_leaf: &mut Option<(String, Option<String>, Vec<String>)>,
    piecewise_depth: &mut usize,
    model: &mut ScientificModel,
) {
    if tag == "csymbol"
        && attrs
            .get("definitionURL")
            .map(|u| u.contains("delay"))
            .unwrap_or(false)
    {
        model.has_delays = true;
    }
    if tag == "piecewise" {
        if *piecewise_depth == 0 {
            stack.push(MathFrame::Piecewise);
        }
        *piecewise_depth += 1;
        return;
    }
    if *piecewise_depth > 0 {
        return;
    }
    match tag {
        "lambda" => stack.push(MathFrame::Lambda {
            params: Vec::new(),
            body: None,
        }),
        "bvar" => stack.push(MathFrame::Bvar(None)),
        "apply" => stack.push(MathFrame::Apply {
            op: None,
            user_fn: None,
            expect_head: true,
            args: Vec::new(),
        }),
        "ci" => *active_leaf = Some(("ci".to_string(), None, vec![String::new()])),
        "cn" => {
            *active_leaf = Some((
                "cn".to_string(),
                attrs.get("type").cloned(),
                vec![String::new()],
            ))
        }
        "csymbol" => {
            push_raw_expr(
                stack,
                RawMathExpr::Core(MathExpr::Unknown("csymbol".to_string())),
            );
        }
        _ => {}
    }
}

fn handle_math_empty(
    tag: &str,
    attrs: &BTreeMap<String, String>,
    stack: &mut [MathFrame],
    active_leaf: &mut Option<(String, Option<String>, Vec<String>)>,
    piecewise_depth: usize,
    model: &mut ScientificModel,
) {
    if tag == "csymbol"
        && attrs
            .get("definitionURL")
            .map(|u| u.contains("delay"))
            .unwrap_or(false)
    {
        model.has_delays = true;
    }
    if piecewise_depth > 0 {
        return;
    }
    if tag == "sep" {
        if let Some((_, _, ref mut parts)) = active_leaf {
            parts.push(String::new());
        }
        return;
    }
    if let Some(MathFrame::Apply {
        op, expect_head, ..
    }) = stack.last_mut()
    {
        if *expect_head {
            *op = Some(tag.to_string());
            *expect_head = false;
            return;
        }
    }
    // MathML empty constant elements inside expressions (avoid silently dropping `<pi/>` or `<exponentiale/>`!)
    match tag {
        "pi" => push_raw_expr(
            stack,
            RawMathExpr::Core(MathExpr::Const(std::f64::consts::PI)),
        ),
        "exponentiale" => push_raw_expr(
            stack,
            RawMathExpr::Core(MathExpr::Const(std::f64::consts::E)),
        ),
        "infinity" | "notanumber" | "true" | "false" => {
            push_raw_expr(stack, RawMathExpr::Core(MathExpr::Unknown(tag.to_string())))
        }
        _ => {}
    }
}

fn finish_leaf(leaf_tag: &str, cn_type: Option<&str>, parts: &[String], stack: &mut [MathFrame]) {
    if matches!(stack.last(), Some(MathFrame::Piecewise)) {
        return;
    }
    if leaf_tag == "ci" {
        let name = parts.join("").trim().to_string();
        if name.is_empty() {
            return;
        }
        if let Some(MathFrame::Bvar(ref mut slot)) = stack.last_mut() {
            *slot = Some(name);
            return;
        }
        if let Some(MathFrame::Apply {
            user_fn,
            expect_head,
            ..
        }) = stack.last_mut()
        {
            if *expect_head {
                *user_fn = Some(name);
                *expect_head = false;
                return;
            }
        }
        push_raw_expr(stack, RawMathExpr::Core(MathExpr::Var(name)));
    } else if leaf_tag == "cn" {
        let val_opt: Option<f64> = match cn_type {
            Some("e-notation") if parts.len() >= 2 => {
                format!("{}e{}", parts[0].trim(), parts[1].trim())
                    .parse::<f64>()
                    .ok()
            }
            Some("rational") if parts.len() >= 2 => {
                let a = parts[0].trim().parse::<f64>().ok();
                let b = parts[1].trim().parse::<f64>().ok();
                match (a, b) {
                    (Some(x), Some(y)) if y != 0.0 => Some(x / y),
                    _ => None,
                }
            }
            _ => parts.join("").trim().parse::<f64>().ok(),
        };
        let expr = match val_opt {
            Some(v) => RawMathExpr::Core(MathExpr::Const(v)),
            None => RawMathExpr::Core(MathExpr::Unknown(parts.join(""))),
        };
        push_raw_expr(stack, expr);
    }
}

fn push_raw_expr(stack: &mut [MathFrame], expr: RawMathExpr) {
    match stack.last_mut() {
        Some(MathFrame::Apply {
            args, expect_head, ..
        }) => {
            *expect_head = false;
            args.push(expr);
        }
        Some(MathFrame::Lambda { body, .. }) => *body = Some(expr),
        Some(MathFrame::Root(v)) => v.push(expr),
        _ => {}
    }
}

fn build_raw_apply(
    op: Option<&str>,
    user_fn: Option<String>,
    mut args: Vec<RawMathExpr>,
) -> RawMathExpr {
    if let Some(fn_id) = user_fn {
        return RawMathExpr::Call(fn_id, args);
    }
    match op {
        Some("plus") => RawMathExpr::Add(args),
        Some("times") => RawMathExpr::Mul(args),
        Some("minus") => {
            if args.len() == 1 {
                RawMathExpr::Neg(Box::new(args.remove(0)))
            } else if args.len() >= 2 {
                let a = args.remove(0);
                let b = args.remove(0);
                RawMathExpr::Sub(Box::new(a), Box::new(b))
            } else {
                RawMathExpr::Core(MathExpr::Unknown("minus".to_string()))
            }
        }
        Some("divide") if args.len() == 2 => {
            if let (Some(b), Some(a)) = (args.pop(), args.pop()) {
                RawMathExpr::Div(Box::new(a), Box::new(b))
            } else {
                RawMathExpr::Core(MathExpr::Unknown("divide".to_string()))
            }
        }
        Some("power") if args.len() == 2 => {
            if let (Some(b), Some(a)) = (args.pop(), args.pop()) {
                RawMathExpr::Pow(Box::new(a), Box::new(b))
            } else {
                RawMathExpr::Core(MathExpr::Unknown("power".to_string()))
            }
        }
        Some("exp") if args.len() == 1 => match args.pop() {
            Some(a) => RawMathExpr::Exp(Box::new(a)),
            None => RawMathExpr::Core(MathExpr::Unknown("exp".to_string())),
        },
        Some("ln") if args.len() == 1 => match args.pop() {
            Some(a) => RawMathExpr::Ln(Box::new(a)),
            None => RawMathExpr::Core(MathExpr::Unknown("ln".to_string())),
        },
        other => RawMathExpr::Core(MathExpr::Unknown(other.unwrap_or("unknown_op").to_string())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    #[test]
    fn parses_function_definition_e_notation_and_exact_decimal() {
        let xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<sbml xmlns="http://www.sbml.org/sbml/level2/version4" level="2" version="4">
  <model id="mm_fn_test">
    <listOfFunctionDefinitions>
      <functionDefinition id="mm_rate">
        <math xmlns="http://www.w3.org/1998/Math/MathML">
          <lambda>
            <bvar><ci>Vmax</ci></bvar>
            <bvar><ci>S</ci></bvar>
            <bvar><ci>Km</ci></bvar>
            <apply><divide/>
              <apply><times/><ci>Vmax</ci><ci>S</ci></apply>
              <apply><plus/><ci>Km</ci><ci>S</ci></apply>
            </apply>
          </lambda>
        </math>
      </functionDefinition>
    </listOfFunctionDefinitions>
    <listOfCompartments>
      <compartment id="cell" size="0.1" constant="true"/>
    </listOfCompartments>
    <listOfSpecies>
      <species id="S" compartment="cell" initialConcentration="1.0"/>
      <species id="P" compartment="cell" initialConcentration="0.0"/>
    </listOfSpecies>
    <listOfReactions>
      <reaction id="R1" reversible="false">
        <listOfReactants><speciesReference species="S" stoichiometry="1"/></listOfReactants>
        <listOfProducts><speciesReference species="P" stoichiometry="1"/></listOfProducts>
        <kineticLaw>
          <math xmlns="http://www.w3.org/1998/Math/MathML">
            <apply>
              <ci>mm_rate</ci>
              <cn type="e-notation">1.5<sep/>-3</cn>
              <ci>S</ci>
              <cn>0.5</cn>
            </apply>
          </math>
        </kineticLaw>
      </reaction>
    </listOfReactions>
  </model>
</sbml>"#;
        let m = parse_sbml(xml).unwrap();
        assert_eq!(m.function_definitions_inlined, 1);
        assert_eq!(
            m.compartments["cell"].size,
            BigRational::new(BigInt::from(1), BigInt::from(10))
        );
        let law = m.reactions[0].kinetic_law.as_ref().unwrap();
        assert!(matches!(law, MathExpr::Div(_, _)));
    }
}
