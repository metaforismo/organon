/-
  OrganonAudit.Main
  Hardened offline kernel-level auditor for RLVR and certificate verification:
    - Loads LockedSpec and Candidate .olean with `trustLevel := 0`, `loadExts := false`
    - Enforces strict module import whitelist (`Init`, `OrganonKernel`, exact `specMod`, exact `candMod`)
    - Enforces that `candSol` is genuinely defined inside `candMod` (blocks proof aliasing)
    - Verifies `TargetProp : Prop` and `Kernel.isDefEq` against immutable LockedSpec
    - Walks the FULL transitive dependency DAG (including Init wrappers!) to verify
      that the entire axiom cone is a subset of `{propext, Classical.choice, Quot.sound}`
      and blocks `unsafe`, `extern`, `implemented_by`, and candidate `opaque`/`partial`
    - Emits RFC 8259 JSON via `Lean.Json`
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def allowedBasePrefixes : List String :=
  ["Init", "OrganonKernel"]

def isAllowedModuleName (specMod candMod n : Name) : Bool :=
  if n == specMod || n == candMod then
    true
  else
    let s := n.toString
    allowedBasePrefixes.any fun pref => s == pref || s.startsWith (pref ++ ".")

structure AuditState where
  visited     : NameSet := {}
  axiomsFound : Array Name := #[]
  violations  : Array String := #[]

/-- Full transitive dependency DAG walk.
    CRITICAL: NEVER short-circuits on `Init`/base modules so wrappers around
    `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx` cannot slip through. -/
partial def walkDeps (env : Environment) (candModIdx : ModuleIdx) (name : Name) :
    StateM AuditState Unit := do
  let st ← get
  if st.visited.contains name then return
  modify fun s => { s with visited := s.visited.insert name }
  let isCand := env.getModuleIdxFor? name == some candModIdx
  if isCand then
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
        modify fun s => { s with violations := s.violations.push s!"FORBIDDEN_AXIOM:{name}" }
    | .opaqueInfo _ =>
      if isCand then
        modify fun s => { s with violations := s.violations.push s!"CANDIDATE_OPAQUE_OR_PARTIAL:{name}" }
      else
        for d in cinfo.type.getUsedConstantsAsSet do
          walkDeps env candModIdx d
        if let some val := cinfo.value? then
          for d in val.getUsedConstantsAsSet do
            walkDeps env candModIdx d
    | .quotInfo _ => pure ()
    | _ =>
      for d in cinfo.type.getUsedConstantsAsSet do
        walkDeps env candModIdx d
      if let some val := cinfo.value? then
        for d in val.getUsedConstantsAsSet do
          walkDeps env candModIdx d

def main (args : List String) : IO UInt32 := do
  if args.length < 4 then
    IO.eprintln "Usage: organon-audit-bin <LockedSpecMod> <TargetPropFQN> <CandMod> <CandSolutionFQN>"
    return 2
  let specMod    := args[0]!.toName
  let targetProp := args[1]!.toName
  let candMod    := args[2]!.toName
  let candSol    := args[3]!.toName
  initSearchPath (← findSysroot)
  -- 1. Load LockedSpec cleanly with trustLevel := 0 and loadExts := false
  let envSpec ← importModules #[{ module := specMod }] {} 0 false
  let some specInfo := envSpec.find? targetProp
    | do
        let j := Json.mkObj [("ok", false), ("violations", Json.arr #["SPEC_TARGET_NOT_FOUND"])]
        IO.println j.compress
        return 1
  -- 2. Load Candidate + LockedSpec with trustLevel := 0 and loadExts := false
  let env ← importModules #[{ module := specMod }, { module := candMod }] {} 0 false
  let mut violations : Array String := #[]
  -- 3. Strict exact module whitelist (`Init`, `OrganonKernel`, exact `specMod`, exact `candMod`)
  for m in env.header.moduleNames do
    if !(isAllowedModuleName specMod candMod m) then
      violations := violations.push s!"DISALLOWED_IMPORT:{m}"
  -- 4. Verify TargetProp actually has type Prop (Sort 0) and empty universe params
  if !specInfo.levelParams.isEmpty then
    violations := violations.push "SPEC_UNIVERSE_POLYMORPHIC"
  match Kernel.whnf env {} specInfo.type with
  | .ok (.sort .zero) => pure ()
  | _ => violations := violations.push "SPEC_NOT_A_PROP"
  let mut axiomsFound : Array Name := #[]
  let mut visitedCount : Nat := 0
  match env.getModuleIdx? candMod with
  | none =>
    violations := violations.push s!"CANDIDATE_MODULE_NOT_LOADED:{candMod}"
  | some candIdx =>
    if candSol.isAnonymous then
      violations := violations.push "INVALID_SOLUTION_NAME"
    else if env.getModuleIdxFor? candSol != some candIdx then
      violations := violations.push s!"PROOF_ALIASING_NON_CANDIDATE_MODULE:{candSol}"
    else
      match env.find? candSol with
      | none =>
        violations := violations.push s!"CANDIDATE_SOLUTION_NOT_FOUND:{candSol}"
      | some candInfo =>
        if !candInfo.levelParams.isEmpty then
          violations := violations.push "CANDIDATE_UNIVERSE_PARAM_MISMATCH"
        match candInfo with
        | .thmInfo _ | .defnInfo _ => pure ()
        | _ => violations := violations.push "CANDIDATE_INVALID_DECL_KIND"
        -- Pure kernel definitional equality check (zero MetaM, zero user macros)
        let expectedType := mkConst targetProp []
        match Kernel.isDefEq env {} candInfo.type expectedType with
        | .ok true => pure ()
        | .ok false => violations := violations.push "SPEC_TYPE_MISMATCH"
        | .error _ => violations := violations.push "KERNEL_DEF_EQ_ERROR"
        let (_, st) := (walkDeps env candIdx candSol).run {}
        axiomsFound := st.axiomsFound
        visitedCount := st.visited.size
        violations := violations ++ st.violations
  let ok := violations.isEmpty
  let resp := Json.mkObj [
    ("ok", ok),
    ("status", if ok then "VERIFIED" else "AUDIT_REJECTED"),
    ("visited_constants", visitedCount),
    ("axioms", Json.arr (axiomsFound.map fun n => Json.str n.toString)),
    ("violations", Json.arr (violations.map Json.str))
  ]
  IO.println resp.compress
  return if ok then 0 else 1
