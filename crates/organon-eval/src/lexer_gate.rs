//! Hardened comment-aware, string-aware, and char-literal-aware Lean 4 lexical gate.
//!
//! Defends Layer 1 before any code ever reaches `OrganonDaemon` or Lean's elaborator:
//!   - Nested Lean 4 block comments `/- /- ... -/ -/`
//!   - Line comments `-- ...`
//!   - Escaped string literals `"..."`
//!   - Lean 4 char literals `'a'`, `'"'`, `'\''` (defeats quote-smuggling exploits!)
//!   - Distinguishes identifier primes (`x'`, `f''`) from char literals
//!   - Blocks backtick names (`` `sorry ``), French quotes (`«...»`), `import`, compile-time RCE
//!     (`#eval`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`), compiler/kernel bypasses
//!     (`sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, `csimp`,
//!     `unsafe`, `partial`, `opaque`, `axiom`, `extern`, `implemented_by`, `init`, `builtin_init`),
//!     syntax/macro hijacking (`macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `notation`,
//!     `infix`, `prefix`, `postfix`, `declare_syntax_cat`), and `set_option`.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LexerViolation {
    pub line: usize,
    pub token: String,
    pub reason: String,
}

const STRICT_FORBIDDEN_TOKENS: &[(&str, &str)] = &[
    ("sorry", "Incomplete proof tactic `sorry` forbidden"),
    ("sorryAx", "Direct `sorryAx` axiom reference forbidden"),
    ("admit", "Incomplete proof tactic `admit` forbidden"),
    (
        "native_decide",
        "C++ compiler bypass `native_decide` forbidden",
    ),
    (
        "ofReduceBool",
        "Direct `Lean.ofReduceBool` bypass forbidden",
    ),
    ("ofReduceNat", "Direct `Lean.ofReduceNat` bypass forbidden"),
    ("reduceBool", "Direct `Lean.reduceBool` bypass forbidden"),
    ("reduceNat", "Direct `Lean.reduceNat` bypass forbidden"),
    (
        "trustCompiler",
        "Direct `Lean.trustCompiler` bypass forbidden",
    ),
    ("lcProof", "Low-level compiler bypass `lcProof` forbidden"),
    ("unsafe", "`unsafe` declarations forbidden"),
    ("partial", "Non-terminating `partial` recursion forbidden"),
    ("opaque", "User `opaque` declarations forbidden"),
    ("axiom", "Custom user `axiom` declarations forbidden"),
    ("extern", "FFI `@[extern]` binding forbidden"),
    (
        "implemented_by",
        "Runtime override `@[implemented_by]` forbidden",
    ),
    ("csimp", "Compiler replacement `@[csimp]` forbidden"),
    (
        "init",
        "Module initializer `@[init]` forbidden (compile-time RCE)",
    ),
    (
        "builtin_init",
        "Builtin initializer `@[builtin_init]` forbidden (RCE)",
    ),
    ("initialize", "Compile-time IO `initialize` forbidden (RCE)"),
    (
        "builtin_initialize",
        "Compile-time IO `builtin_initialize` forbidden (RCE)",
    ),
    ("macro", "Macro extension forbidden in strict RLVR"),
    (
        "macro_rules",
        "Macro rules extension forbidden in strict RLVR",
    ),
    ("syntax", "Syntax extension forbidden in strict RLVR"),
    (
        "declare_syntax_cat",
        "Syntax category extension forbidden in strict RLVR",
    ),
    ("notation", "Custom notation forbidden in strict RLVR"),
    ("infix", "Custom infix notation forbidden in strict RLVR"),
    ("infixl", "Custom infixl notation forbidden in strict RLVR"),
    ("infixr", "Custom infixr notation forbidden in strict RLVR"),
    ("prefix", "Custom prefix notation forbidden in strict RLVR"),
    (
        "postfix",
        "Custom postfix notation forbidden in strict RLVR",
    ),
    ("elab", "Custom elaborator forbidden in strict RLVR"),
    (
        "elab_rules",
        "Custom elaborator rules forbidden in strict RLVR",
    ),
    (
        "command_elab",
        "Custom command elaborator forbidden in strict RLVR",
    ),
    (
        "term_elab",
        "Custom term elaborator forbidden in strict RLVR",
    ),
    (
        "tactic_elab",
        "Custom tactic elaborator forbidden in strict RLVR",
    ),
    (
        "by_elab",
        "Inline elaborator `by_elab` forbidden in strict RLVR",
    ),
    (
        "register_simp_attr",
        "Registering global simp attributes forbidden",
    ),
    (
        "register_tactic_extension",
        "Registering tactic extensions forbidden",
    ),
    ("def_cmd", "Custom command definition forbidden"),
    (
        "env_extension",
        "Environment extension registration forbidden",
    ),
    ("override", "Override attribute forbidden"),
    ("unsafeCast", "Type-unsound `unsafeCast` forbidden"),
    (
        "set_option",
        "Overriding kernel options / maxHeartbeats forbidden",
    ),
    (
        "import",
        "Dynamic `import` injection forbidden in strict RLVR",
    ),
    ("#eval", "Compile-time execution `#eval` forbidden (RCE)"),
    ("#reduce", "Unbounded `#reduce` forbidden"),
    (
        "#print",
        "Diagnostic `#print` command forbidden in strict RLVR",
    ),
    (
        "#check",
        "Diagnostic `#check` command forbidden in strict RLVR",
    ),
    (
        "#synth",
        "Diagnostic `#synth` command forbidden in strict RLVR",
    ),
    ("#guard", "Command `#guard` forbidden in strict RLVR"),
    (
        "#guard_msgs",
        "Command `#guard_msgs` forbidden in strict RLVR",
    ),
    (
        "run_cmd",
        "Arbitrary MetaM `run_cmd` execution forbidden (RCE)",
    ),
    (
        "run_elab",
        "Arbitrary Elab `run_elab` execution forbidden (RCE)",
    ),
    (
        "run_meta",
        "Arbitrary MetaM `run_meta` execution forbidden (RCE)",
    ),
    (
        "run_tac",
        "Arbitrary TacticM `run_tac` execution forbidden (RCE)",
    ),
    (
        "export",
        "Namespace `export` aliasing forbidden in strict RLVR",
    ),
    ("#exit", "Command `#exit` forbidden in strict RLVR"),
    ("#lint", "Command `#lint` forbidden in strict RLVR"),
    ("#find", "Command `#find` forbidden in strict RLVR"),
    ("#where", "Command `#where` forbidden in strict RLVR"),
    (
        "#check_failure",
        "Command `#check_failure` forbidden in strict RLVR",
    ),
    (
        "attribute",
        "Standalone `attribute` command forbidden in strict RLVR",
    ),
    (
        "simproc",
        "Custom `simproc` meta execution forbidden in strict RLVR",
    ),
    (
        "dsimproc",
        "Custom `dsimproc` meta execution forbidden in strict RLVR",
    ),
    (
        "simproc_decl",
        "Custom `simproc_decl` forbidden in strict RLVR",
    ),
    (
        "dsimproc_decl",
        "Custom `dsimproc_decl` forbidden in strict RLVR",
    ),
    (
        "builtin_simproc",
        "Builtin `simproc` forbidden in strict RLVR",
    ),
    (
        "builtin_dsimproc",
        "Builtin `dsimproc` forbidden in strict RLVR",
    ),
    (
        "initialize_simproc",
        "Simproc initializer forbidden in strict RLVR",
    ),
    (
        "builtin_command_elab",
        "Builtin command elaborator forbidden",
    ),
    ("builtin_term_elab", "Builtin term elaborator forbidden"),
    ("builtin_tactic_elab", "Builtin tactic elaborator forbidden"),
    ("builtin_attr", "Builtin attribute registration forbidden"),
];

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// Comment-aware, string-aware, char-literal-aware strict Lean 4 scanner.
pub fn scan_lean_strict(source: &str) -> Vec<LexerViolation> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut block_comment_depth = 0usize;
    let mut prev_was_ident = false;
    let mut violations = Vec::new();

    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            prev_was_ident = false;
            continue;
        }

        // Nested Lean 4 block comments: /- ... -/
        if i + 1 < len && b == b'/' && bytes[i + 1] == b'-' {
            block_comment_depth += 1;
            i += 2;
            prev_was_ident = false;
            continue;
        }
        if block_comment_depth > 0 {
            if i + 1 < len && b == b'-' && bytes[i + 1] == b'/' {
                block_comment_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }

        // Line comment: -- to newline
        if i + 1 < len && b == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            prev_was_ident = false;
            continue;
        }

        // Char literal: `'x'`, `'"'`, `'\''`, `'\n'` (only when NOT an identifier prime suffix)
        if b == b'\'' && !prev_was_ident {
            i += 1;
            if i < len && bytes[i] == b'\\' {
                i += 1; // skip backslash
                if i < len && bytes[i] != b'\n' {
                    let esc_len = source[i..]
                        .chars()
                        .next()
                        .map(|c| c.len_utf8())
                        .unwrap_or(1);
                    i += esc_len;
                }
                // Skip hex/unicode escape digits until closing quote or newline
                while i < len && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    let step = if bytes[i] < 0x80 {
                        1
                    } else {
                        source[i..]
                            .chars()
                            .next()
                            .map(|c| c.len_utf8())
                            .unwrap_or(1)
                    };
                    i += step;
                }
            } else if i < len && bytes[i] != b'\n' {
                let ch_len = source[i..]
                    .chars()
                    .next()
                    .map(|c| c.len_utf8())
                    .unwrap_or(1);
                i += ch_len;
            }
            if i < len && bytes[i] == b'\'' {
                i += 1;
            } else {
                violations.push(LexerViolation {
                    line,
                    token: "'".to_string(),
                    reason: "Unterminated or malformed char literal".to_string(),
                });
            }
            prev_was_ident = false;
            continue;
        }

        // Block Lean 4 interpolated strings `s!"..."`, `m!"..."`, `f!"..."` because `{...}`
        // inside interpolated strings executes arbitrary Lean expressions!
        if b == b'!' && i + 1 < len && bytes[i + 1] == b'"' {
            violations.push(LexerViolation {
                line,
                token: "!\"".to_string(),
                reason: "Interpolated string literal `!...\"` forbidden in strict RLVR (can embed executable `{...}`)"
                    .to_string(),
            });
            i += 2;
            prev_was_ident = false;
            continue;
        }

        // Block Lean 4 raw string literals `r#"..."#` / `r##"..."##` (defeats raw-quote desync smuggling!)
        if b == b'r' && !prev_was_ident && i + 1 < len && bytes[i + 1] == b'#' {
            let mut k = i + 1;
            while k < len && bytes[k] == b'#' {
                k += 1;
            }
            if k < len && bytes[k] == b'"' {
                violations.push(LexerViolation {
                    line,
                    token: "r#\"".to_string(),
                    reason: "Raw string literal `r#\"...\"#` forbidden in strict RLVR (quote-smuggling defense)"
                        .to_string(),
                });
                i = k + 1;
                prev_was_ident = false;
                continue;
            }
        }

        // String literal: `"..."` with escape handling
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    if bytes[i + 1] == b'\n' {
                        line += 1;
                    }
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            if !closed {
                violations.push(LexerViolation {
                    line,
                    token: "\"".to_string(),
                    reason: "Unterminated string literal".to_string(),
                });
            }
            prev_was_ident = false;
            continue;
        }

        // Block French-quote escaped identifiers `«...»` (UTF-8 bytes 0xC2 0xAB)
        if b == 0xC2 && i + 1 < len && bytes[i + 1] == 0xAB {
            violations.push(LexerViolation {
                line,
                token: "«...»".to_string(),
                reason: "Escaped identifiers «...» forbidden in strict RLVR".to_string(),
            });
            i += 2;
            prev_was_ident = false;
            continue;
        }

        // Extract command (`#eval`) or dotted/plain identifier segment (`Lean.ofReduceBool`)
        if b == b'#' || b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let tok = &source[start..i];
            for &(forb, reason) in STRICT_FORBIDDEN_TOKENS {
                if tok == forb {
                    violations.push(LexerViolation {
                        line,
                        token: tok.to_string(),
                        reason: reason.to_string(),
                    });
                }
            }
            prev_was_ident = true;
            continue;
        }

        // Advance cleanly by full UTF-8 character width so multi-byte Lean math symbols (→, ∀, ≤) never slice mid-char.
        // Preserve `prev_was_ident = true` for Unicode alphabetic/subscript identifier chars (e.g., `α'`, `x₁'`) so
        // prime suffixes are not mistaken for char literals.
        let ch = source[i..].chars().next().unwrap_or('\0');
        prev_was_ident = ch.is_alphabetic() || matches!(ch, '₀'..='₉' | 'ₐ'..='ₜ');
        i += ch.len_utf8();
    }

    if block_comment_depth > 0 {
        violations.push(LexerViolation {
            line,
            token: "/-".to_string(),
            reason: "Unclosed block comment".to_string(),
        });
    }

    violations
}
