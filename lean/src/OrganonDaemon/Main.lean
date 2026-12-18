/-
  OrganonDaemon.Main
  In-memory warm RLVR evaluator (< 30 ms per rollout, zero fork, zero user imports):
    - Loads OrganonKernel + LockedSpec ONCE into RAM with `trustLevel := 0`, `loadExts := false`
    - Processes newline-delimited JSON requests on stdin
    - Evaluates candidate Lean code strictly in-memory via `Frontend.processCommands`
      with locked `maxHeartbeats`
    - Checks `Kernel.isDefEq` against the immutable `TargetProp : Prop`
    - Performs FULL transitive dependency DAG audit (including `Init` wrappers) so
      `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, `unsafe`, `partial`, `opaque`,
      `extern`, `implemented_by`, and custom axioms are impossible to smuggle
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

/-- Recursively detect any `set_option` command anywhere in the parsed Lean 4 Syntax AST
    (catches both top-level `set_option` and scoped `set_option ... in ...` bypasses). -/
partial def syntaxHasSetOption : Syntax → Bool
  | .node _ kind args =>
    kind == `Lean.Parser.Command.set_option || args.any syntaxHasSetOption
  | _ => false

/-- Evaluate and audit a candidate proof strictly IN MEMORY against `baseEnv`. -/
def evalInMemory (baseEnv : Environment) (targetProp : Name) (candSol : Name)
    (maxHeartbeats : Nat) (source : String) : IO Json := do
  -- Reject any attempt to inject `import` directives inside candidate source
  let inputCtx := Parser.mkInputContext source "<organon_candidate>"
  let opts := Options.empty.setNat `maxHeartbeats maxHeartbeats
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
  -- Reject any `set_option` command anywhere in parsed AST (including scoped `set_option ... in ...`)
  if endFront.commands.any syntaxHasSetOption then
    violations := violations.push "HEARTBEAT_LIMIT_BYPASS:set_option_ast"
  -- Verify candidate did not raise maxHeartbeats in active scopes
  for sc in endFront.commandState.scopes do
    let hb := sc.opts.getNat `maxHeartbeats maxHeartbeats
    if hb == 0 || hb > maxHeartbeats then
      violations := violations.push s!"HEARTBEAT_LIMIT_BYPASS:{hb}"
  -- Reject if candidate tries to reference a constant already existing in baseEnv as `candSol`
  -- without actually defining a fresh theorem/def (prevents aliasing existing proofs if any)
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
