/-
  OrganonDaemon.Main
  In-memory warm RLVR evaluator (< 30 ms per rollout, zero fork, zero user imports):
    - Loads OrganonKernel + LockedSpec ONCE into RAM with `trustLevel := 0`, `loadExts := false`
    - Processes newline-delimited JSON requests on stdin
    - Pre-parses EVERY command via `Parser.parseCommand` and enforces a strict AST security
      gate BEFORE elaboration so `#eval`, `initialize`, `builtin_initialize`, `run_cmd`,
      `macro`, `syntax`, `elab`, `set_option`, and `import` can NEVER execute even if
      Layer-1 `lexer_gate` is bypassed
    - Rejects proof aliasing (`baseEnv.contains candSol` or `candSol.isAnonymous`)
    - Checks `Kernel.isDefEq` against the immutable `TargetProp : Prop`
    - Performs FULL transitive dependency DAG audit (including `Init` wrappers)
    - Emits guaranteed-valid RFC 8259 JSON via `Lean.Json`
-/

import Lean

open Lean
open Lean.Elab

def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

structure WalkState where
  visited     : NameSet := {}
  axiomsFound : Array Name := #[]
  violations  : Array String := #[]

/-- Full transitive DAG audit:
    - For constants introduced by the candidate (not in `baseEnv`), blocks `extern`,
      `implemented_by`, `unsafe`, custom axioms, and `opaque`/`partial`.
    - For ALL constants (including `baseEnv`/`Init`), recurses through dependencies so
      no wrapper around `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` can hide! -/
partial def walkDeps (env : Environment) (baseEnv : Environment) (name : Name) :
    StateM WalkState Unit := do
  let st ← get
  if st.visited.contains name then return
  modify fun s => { s with visited := s.visited.insert name }
  let inBase := baseEnv.contains name
  if !inBase then
    if isExtern env name then
      modify fun s => { s with violations := s.violations.push s!"EXTERN_BYPASS:{name}" }
    if (Compiler.getImplementedBy? env name).isSome then
      modify fun s => { s with violations := s.violations.push s!"IMPLEMENTED_BY_BYPASS:{name}" }
  match env.find? name with
  | none =>
    modify fun s => { s with violations := s.violations.push s!"MISSING_CONSTANT:{name}" }
  | some cinfo =>
    if cinfo.isUnsafe then
      modify fun s => { s with violations := s.violations.push s!"UNSAFE_CONSTANT:{name}" }
    match cinfo with
    | .axiomInfo _ =>
      modify fun s => { s with axiomsFound := s.axiomsFound.push name }
      if !(allowedAxioms.contains name) then
        let tag := if inBase then "FORBIDDEN_BASE_AXIOM" else "CANDIDATE_CUSTOM_AXIOM"
        modify fun s => { s with violations := s.violations.push s!"{tag}:{name}" }
    | .opaqueInfo _ =>
      if !inBase then
        modify fun s => { s with violations := s.violations.push s!"CANDIDATE_OPAQUE_OR_PARTIAL:{name}" }
      else
        for d in cinfo.type.getUsedConstantsAsSet do
          walkDeps env baseEnv d
        if let some val := cinfo.value? then
          for d in val.getUsedConstantsAsSet do
            walkDeps env baseEnv d
    | .quotInfo _ => pure ()
    | _ =>
      for d in cinfo.type.getUsedConstantsAsSet do
        walkDeps env baseEnv d
      if let some val := cinfo.value? then
        for d in val.getUsedConstantsAsSet do
          walkDeps env baseEnv d

/-- Recursively detect any `set_option` node anywhere in the parsed Lean 4 Syntax AST
    (catches command-, term-, and tactic-level `set_option` bypasses). -/
partial def syntaxHasSetOption : Syntax → Bool
  | .node _ kind args =>
    let ks := kind.toString
    kind == `Lean.Parser.Command.set_option ||
    ks.endsWith ".set_option" ||
    ks.endsWith ".setOption" ||
    args.any syntaxHasSetOption
  | _ => false

/-- Pre-elaboration AST gate: detects metaprogramming / IO / command / attribute execution nodes
    (`#eval`, `#eval!`, `initialize`, `builtin_initialize`, `run_cmd`, `run_meta`, `run_tac`,
    `macro`, `syntax`, `elab`, `notation`, `export`, `attribute`, `simproc`, `#guard_msgs`,
    `#reduce`, `#print`, `#check`, `#synth`, `#lint`, `import`, `@[init/extern/implemented_by/csimp]`)
    BEFORE elaboration. -/
partial def syntaxForbiddenMetaKind : Syntax → Option String
  | .node _ kind args =>
    let ks := kind.toString
    let blocked : List String := [
      "Lean.Parser.Command.eval",
      "Lean.Parser.Command.evalBang",
      "Lean.Parser.Command.reduce",
      "Lean.Parser.Command.check",
      "Lean.Parser.Command.print",
      "Lean.Parser.Command.synth",
      "Lean.Parser.Command.guard",
      "Lean.Parser.Command.guardMsgs",
      "Lean.Parser.Command.lint",
      "Lean.Parser.Command.initialize",
      "Lean.Parser.Command.builtin_initialize",
      "Lean.Parser.Command.runCmd",
      "Lean.Parser.Command.runMeta",
      "Lean.Parser.Command.macro",
      "Lean.Parser.Command.macro_rules",
      "Lean.Parser.Command.syntax",
      "Lean.Parser.Command.syntaxAbbrev",
      "Lean.Parser.Command.declare_syntax_cat",
      "Lean.Parser.Command.elab",
      "Lean.Parser.Command.elab_rules",
      "Lean.Parser.Command.notation",
      "Lean.Parser.Command.prefix",
      "Lean.Parser.Command.infix",
      "Lean.Parser.Command.infixl",
      "Lean.Parser.Command.infixr",
      "Lean.Parser.Command.postfix",
      "Lean.Parser.Command.export",
      "Lean.Parser.Command.exit",
      "Lean.Parser.Command.attribute",
      "Lean.Parser.Command.simproc",
      "Lean.Parser.Command.dsimproc",
      "Lean.Parser.Command.builtin_simproc",
      "Lean.Parser.Command.builtin_dsimproc",
      "Lean.Parser.Command.import",
      "Lean.Parser.Module.import",
      "Lean.Parser.Tactic.runTac",
      "Lean.Parser.Attr.extern",
      "Lean.Parser.Attr.implemented_by",
      "Lean.Parser.Attr.init",
      "Lean.Parser.Attr.builtin_init",
      "Lean.Parser.Attr.csimp"
    ]
    if blocked.any (fun b => ks == b || ks.startsWith (b ++ ".")) then
      some ks
    else if ks == "Lean.Parser.Attr.simple" then
      -- Also catch custom/unknown attribute names matching dangerous compiler/init attributes
      let txt := (Syntax.node .none kind args).prettyPrint.pretty
      let hasSub (needle : String) : Bool := (txt.splitOn needle).length > 1
      if hasSub "extern" || hasSub "implemented_by" ||
         hasSub "csimp" || hasSub "init" then
        some s!"Lean.Parser.Attr.simple({txt.trim})"
      else
        args.findSome? syntaxForbiddenMetaKind
    else
      args.findSome? syntaxForbiddenMetaKind
  | _ => none

/-- Pre-parse EVERY command in `source` BEFORE running elaboration.
    NEVER falls through to `Frontend.processCommands` on parse errors or fuel exhaustion:
    any syntax error aborts immediately (no unparsed tail can sneak past the gate), and
    exceeding the 2048-command cap is rejected as `TOO_MANY_COMMANDS`. -/
def preParseAuditCommands (baseEnv : Environment) (opts : Options) (source : String) :
    Array Syntax × Array String × Array String := Id.run do
  let inputCtx := Parser.mkInputContext source "<organon_candidate>"
  let pmctx : Parser.ParserModuleContext := { env := baseEnv, options := opts }
  let mut pstate : Parser.ModuleParserState := {}
  let mut cmds : Array Syntax := #[]
  let mut viols : Array String := #[]
  let mut parseErrs : Array String := #[]
  let mut reachedEof : Bool := false
  let mut fuel : Nat := 2048
  while fuel > 0 do
    fuel := fuel - 1
    let (cmd, nextState, msgs) := Parser.parseCommand inputCtx pmctx pstate {}
    if msgs.hasErrors then
      parseErrs := parseErrs.push "PRE_ELAB_SYNTAX_ERROR"
      break
    if Parser.isTerminalCommand cmd then
      reachedEof := true
      break
    cmds := cmds.push cmd
    if syntaxHasSetOption cmd then
      viols := viols.push "HEARTBEAT_LIMIT_BYPASS:set_option_ast"
    if let some fk := syntaxForbiddenMetaKind cmd then
      viols := viols.push s!"FORBIDDEN_COMMAND_AST:{fk}"
    if nextState.pos <= pstate.pos then
      parseErrs := parseErrs.push "PRE_ELAB_PARSER_STALLED"
      break
    pstate := nextState
  if !reachedEof && parseErrs.isEmpty then
    viols := viols.push "TOO_MANY_COMMANDS:exceeded_2048_limit"
  return (cmds, viols, parseErrs)

/-- Evaluate and audit a candidate proof strictly IN MEMORY against `baseEnv`. -/
def evalInMemory (baseEnv : Environment) (targetProp : Name) (candSol : Name)
    (maxHeartbeats : Nat) (source : String) : IO Json := do
  -- 0. Reject empty/anonymous solution names and proof aliasing against baseEnv BEFORE elaboration
  if candSol.isAnonymous then
    return Json.mkObj [
      ("ok", false),
      ("status", "AUDIT_REJECTED"),
      ("reward", Json.num 0),
      ("visited_constants", 0),
      ("axioms", Json.arr #[]),
      ("violations", Json.arr #[Json.str "INVALID_SOLUTION_NAME"])
    ]
  if baseEnv.contains candSol then
    return Json.mkObj [
      ("ok", false),
      ("status", "AUDIT_REJECTED"),
      ("reward", Json.num 0),
      ("visited_constants", 0),
      ("axioms", Json.arr #[]),
      ("violations", Json.arr #[Json.str s!"PROOF_ALIASING_BASE_ENV:{candSol}"])
    ]
  let opts := Options.empty.setNat `maxHeartbeats maxHeartbeats
  -- 1. Pre-elaboration AST security gate (blocks #eval, initialize, macro, elab, set_option,
  --    syntax-error tails, and >2048 command floods BEFORE elaboration ever runs!)
  let (_, preViols, preErrs) := preParseAuditCommands baseEnv opts source
  if !preViols.isEmpty then
    return Json.mkObj [
      ("ok", false),
      ("status", "AUDIT_REJECTED"),
      ("reward", Json.num 0),
      ("visited_constants", 0),
      ("axioms", Json.arr #[]),
      ("violations", Json.arr (preViols.map Json.str))
    ]
  if !preErrs.isEmpty then
    return Json.mkObj [
      ("ok", false),
      ("status", "COMPILE_ERROR"),
      ("reward", Json.num 0),
      ("errors", Json.arr (preErrs.map Json.str))
    ]
  -- 2. Elaborate strictly in-memory with locked maxHeartbeats
  let inputCtx := Parser.mkInputContext source "<organon_candidate>"
  let cmdState := Command.mkState baseEnv {} opts
  let initFront : Frontend.State := {
    commandState := cmdState
    parserState := {}
    cmdPos := 0
  }
  let (_, endFront) ← (Frontend.processCommands).run { inputCtx := inputCtx } |>.run initFront
  let msgs := endFront.commandState.messages
  if msgs.hasErrors then
    let mut errs : Array Json := #[]
    for m in msgs.toList do
      if m.severity == .error && errs.size < 4 then
        let txt ← m.toString
        errs := errs.push (Json.str (txt.take 240))
    return Json.mkObj [
      ("ok", false),
      ("status", "COMPILE_ERROR"),
      ("reward", Json.num 0),
      ("errors", Json.arr errs)
    ]
  let candEnv := endFront.commandState.env
  let mut violations : Array String := #[]
  let mut axiomsFound : Array Name := #[]
  let mut visitedCount : Nat := 0
  -- Defense-in-depth post-elaboration AST check (also verifies any syntax parsed past errors)
  if endFront.commands.any syntaxHasSetOption then
    violations := violations.push "HEARTBEAT_LIMIT_BYPASS:set_option_ast"
  -- Verify candidate did not raise maxHeartbeats in active scopes
  for sc in endFront.commandState.scopes do
    let hb := sc.opts.getNat `maxHeartbeats maxHeartbeats
    if hb == 0 || hb > maxHeartbeats then
      violations := violations.push s!"HEARTBEAT_LIMIT_BYPASS:{hb}"
  match candEnv.find? candSol with
  | none =>
    violations := violations.push s!"SOLUTION_NOT_FOUND:{candSol}"
  | some candInfo =>
    if !candInfo.levelParams.isEmpty then
      violations := violations.push "CANDIDATE_UNIVERSE_PARAM_MISMATCH"
    match candInfo with
    | .thmInfo _ | .defnInfo _ => pure ()
    | _ => violations := violations.push "CANDIDATE_INVALID_DECL_KIND"
    -- Pure kernel definitional equality against immutable LockedSpec targetProp
    match Kernel.isDefEq candEnv {} candInfo.type (mkConst targetProp []) with
    | .ok true => pure ()
    | .ok false => violations := violations.push "SPEC_TYPE_MISMATCH"
    | .error _ => violations := violations.push "KERNEL_DEF_EQ_ERROR"
    let (_, st) := (walkDeps candEnv baseEnv candSol).run {}
    axiomsFound := st.axiomsFound
    visitedCount := st.visited.size
    violations := violations ++ st.violations
  let ok := violations.isEmpty
  return Json.mkObj [
    ("ok", ok),
    ("status", if ok then "VERIFIED" else "AUDIT_REJECTED"),
    ("reward", if ok then Json.num 1 else Json.num 0),
    ("visited_constants", visitedCount),
    ("axioms", Json.arr (axiomsFound.map fun n => Json.str n.toString)),
    ("violations", Json.arr (violations.map Json.str))
  ]

/-- Daemon protocol: one JSON object per line on stdin -> one JSON object per line on stdout.
    Usage: organon-daemon <LockedSpecMod> <TargetPropFQN> [maxHeartbeats] -/
def main (args : List String) : IO UInt32 := do
  if args.length < 2 then
    IO.eprintln "Usage: organon-daemon <LockedSpecMod> <TargetPropFQN> [maxHeartbeats]"
    return 2
  let specMod    := args[0]!.toName
  let targetProp := args[1]!.toName
  let maxHb      := (args.getD 2 "200000").toNat?.getD 200000
  if maxHb == 0 then
    IO.eprintln "maxHeartbeats must be strictly positive (0 disables heartbeat limits)"
    return 6
  initSearchPath (← findSysroot)
  -- Load ONCE into RAM with trustLevel := 0 and loadExts := false
  let baseEnv ← importModules
    #[{ module := `OrganonKernel }, { module := specMod }]
    {} 0 false
  let some specInfo := baseEnv.find? targetProp
    | do
        IO.eprintln s!"Target proposition not found in {specMod}: {targetProp}"
        return 3
  -- Confirm targetProp is a Prop (Sort 0) with no universe parameters
  if !specInfo.levelParams.isEmpty then
    IO.eprintln s!"Target proposition must not be universe-polymorphic: {targetProp}"
    return 4
  match Kernel.whnf baseEnv {} specInfo.type with
  | .ok (.sort .zero) => pure ()
  | _ =>
    IO.eprintln s!"Target constant is not a Prop: {targetProp}"
    return 5
  let readyMsg := Json.mkObj [
    ("ready", true),
    ("spec_module", specMod.toString),
    ("target_prop", targetProp.toString),
    ("max_heartbeats", maxHb)
  ]
  IO.println readyMsg.compress
  (← IO.getStdout).flush
  let stdin  ← IO.getStdin
  let stdout ← IO.getStdout
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trim
    if trimmed.isEmpty then continue
    match Json.parse trimmed with
    | .error e =>
      let errObj := Json.mkObj [("ok", false), ("status", "BAD_JSON"), ("error", e)]
      stdout.putStrLn errObj.compress
    | .ok j =>
      let solName := ((j.getObjValAs? String "solution").toOption.getD "solution").toName
      let code    := (j.getObjValAs? String "lean_code").toOption.getD ""
      let resp ← evalInMemory baseEnv targetProp solName maxHb code
      stdout.putStrLn resp.compress
    stdout.flush
  return 0
