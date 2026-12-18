import Lake

open Lake DSL

package legendre where
  allowNonModules := true
  version := v!"0.1.0"
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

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
