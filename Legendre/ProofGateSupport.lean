import Lean

open Lean Elab Command

private def allowed : Name → Bool
  | `propext | `Classical.choice | `Quot.sound => true
  | _ => false

/-- Audit all constants defined by the project, including private declarations,
unused axioms, and transitive axiom dependencies of theorems and definitions. -/
elab "#audit_legendre" : command => do
  let env ← getEnv
  let modules := env.header.modules.filterMap fun m =>
    if m.module == `Audit || (`Legendre).isPrefixOf m.module then some m.module else none
  if modules.isEmpty then
    throwError "Proof gate was invoked without any project modules"
  let mut state : CollectAxioms.State := {}
  let mut failures : Array String := #[]
  let mut checked := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let some m := env.header.modules[idx.toNat]? | continue
    if !modules.contains m.module then continue
    let prev := state.axioms.size
    let (_, next) := ((CollectAxioms.collect decl).run env).run state
    for ax in next.axioms.extract prev next.axioms.size do
      if !allowed ax then
        failures := failures.push s!"{m.module}: {decl} depends on forbidden axiom {ax}"
    state := next
    checked := checked + 1
  if checked == 0 then
    throwError "Proof gate found no declarations to audit"
  unless failures.isEmpty do
    throwError (String.intercalate "\n" failures.toList)
  logInfo m!"Proof gate passed: {checked} declarations across {modules.size} modules"
