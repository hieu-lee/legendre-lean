import Lake

open Lake DSL

package legendre where
  allowNonModules := true
  version := v!"0.1.0"
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

-- grh-lean's claimed Lean proof of the Riemann hypothesis (compact edition), Apache-2.0.
-- Its theorems enter this project only through the axiom audit of the modules that use them.
require GRH from git
  "https://github.com/lsernau/grh-lean.git" @ "72fead102f663d5c7a407964a13dc0cf9d977207" / "grh-compact"

-- schoenfeld-rh-lean: Schoenfeld's bound for ψ is equivalent to the Riemann hypothesis, Apache-2.0.
require SchoenfeldRH from git
  "https://github.com/AndrewVSutherland/schoenfeld-rh-lean.git" @ "0e52d7b1a83fb548f6395546828a923a2e3d9627"

lean_lib Legendre where
  globs := #[.one `Legendre, .submodules `Legendre, .one `Audit]

@[default_target]
target proofGate pkg : Unit := do
  let some lib := pkg.toPackage.findLeanLib? `Legendre
    | error "Legendre proof library not found"
  let mods ← (← lib.modules.fetch).await
  let files := mods.map (·.leanFile)
  let sources ← pkg.dir.walkDir fun p =>
    pure (p == pkg.dir || !(p.fileName.getD "").startsWith ".")
  for p in sources do
    if p.extension == some "lean" && p != pkg.dir / "lakefile.lean" then
      unless files.contains p do
        error s!"Untracked proof module {p}; place proof sources under Legendre/"
      let source ← IO.FS.readFile p
      unless (source.splitOn "warningAsError").length == 1 do
        error s!"{p}: proof modules may not override the warnings-as-errors policy"
  let lean ← getLean
  let path ← getAugmentedLeanPath
  let built ← lib.leanArts.fetch
  built.mapM fun _ => do
    let wrapper := pkg.dir / ".lake" / "StrictAudit.lean"
    let imports := mods.toList.map (fun m => s!"import {m.name}\n")
    IO.FS.writeFile wrapper (String.join imports ++ "\n#audit_legendre\n")
    proc {
      cmd := lean.toString
      args := #["-DwarningAsError=true", wrapper.toString]
      cwd := some pkg.dir
      env := #[("LEAN_PATH", some path.toString)]
    }
