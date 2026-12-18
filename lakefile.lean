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
  globs := #[.one `Legendre, .submodules `Legendre, .one `Audit, .one `AuditRH]

/-- Direct imports of a module: the `import X` lines before its first other
line (blank lines and `--` comments are skipped). Anything unusual ends the
header early, which can only move a module out of the RH layer (still
audited by `proofGate`) or fail the `AuditRH` coverage check. -/
def headerImports (file : System.FilePath) : IO (Array Lean.Name) := do
  let mut out := #[]
  for raw in (← IO.FS.readFile file).splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "--" then continue
    match line.splitOn " " with
    | ["import", m] => out := out.push m.toName
    | _ => break
  return out

/-- `AuditRH.lean` audits from inside, so its own declarations would escape the
audit. It may hold only one `/-!` … `-/` comment block (delimiters on lines of
their own, no `/-` or `-/` inside), lines `import X`, the required
`#audit_legendre`, and lines `#print axioms X`. -/
def auditOnly (file : System.FilePath) : IO Bool := do
  let mut inComment := false
  let mut audits := false
  for raw in (← IO.FS.readFile file).splitOn "\n" do
    let line := raw.trimAscii.toString
    let words := (line.splitOn " ").filter (!·.isEmpty)
    let delim := (line.splitOn "/-").length > 1 || (line.splitOn "-/").length > 1
    if inComment then
      if line == "-/" then inComment := false
      else if delim then return false
    else if line == "/-!" then inComment := true
    else if line == "#audit_legendre" then audits := true
    else unless line.isEmpty || (words.length == 2 && words[0]! == "import") ||
        (words.length == 3 && words[0]! == "#print" && words[1]! == "axioms") do
      return false
  return audits && !inComment

/-- Modules whose import closure reaches the pinned RH dependencies. -/
def rhNames (imps : Std.HashMap Lean.Name (Array Lean.Name)) : Std.HashSet Lean.Name := Id.run do
  -- Module roots of grh-compact and schoenfeld-rh-lean (see scripts/proof-gate.sh).
  let root (n : Lean.Name) :=
    [`Main, `Statements, `Lib, `New, `Challenge, `Solution, `SchoenfeldRH,
      `PrimeNumberTheoremAnd].contains n.getRoot
  let mut rh : Std.HashSet Lean.Name := {}
  let mut changed := true
  while changed do
    changed := false
    for (n, is) in imps.toList do
      if !rh.contains n && is.any (fun i => root i || rh.contains i) then
        rh := rh.insert n
        changed := true
  return rh

/-- Project modules reachable from `start` through imports. -/
def closure (imps : Std.HashMap Lean.Name (Array Lean.Name)) (start : Lean.Name) :
    Std.HashSet Lean.Name := Id.run do
  let mut seen : Std.HashSet Lean.Name := {}
  let mut todo := #[start]
  for _ in [0:imps.size + 1] do
    let mut next := #[]
    for n in todo do
      unless seen.contains n do
        seen := seen.insert n
        next := next ++ (imps.getD n #[])
    todo := next
  return seen

/-- Builds and audits every module that does not import the RH dependencies. -/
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
  -- Modules that import the RH dependencies load all of Mathlib, so they are
  -- audited by the cached module `AuditRH`, which must import every one of
  -- them. The wrapper below audits the rest on every build.
  let mut imps : Std.HashMap Lean.Name (Array Lean.Name) := {}
  for m in mods do
    imps := imps.insert m.name (← headerImports m.leanFile)
  let rh := rhNames imps
  let covered := closure imps `AuditRH
  for n in rh.toList do
    unless covered.contains n do
      error s!"{n} imports the RH dependencies but AuditRH does not import it"
  unless ← auditOnly (pkg.dir / "AuditRH.lean") do
    error "AuditRH.lean must run #audit_legendre and contain only imports, comments, \
      #audit_legendre and #print axioms"
  for n in [`Legendre, `Audit] do
    if rh.contains n then
      error s!"{n} must not import the RH dependencies; import them from AuditRH"
  let core := mods.filter fun m => !rh.contains m.name
  let lean ← getLean
  let path ← getAugmentedLeanPath
  let built := Job.mixArray (← core.mapM fun m => m.leanArts.fetch)
  built.mapM fun _ => do
    let wrapper := pkg.dir / ".lake" / "StrictAudit.lean"
    let imports := core.toList.map (fun m => s!"import {m.name}\n")
    IO.FS.writeFile wrapper (String.join imports ++ "\n#audit_legendre\n")
    proc {
      cmd := lean.toString
      args := #["-DwarningAsError=true", wrapper.toString]
      cwd := some pkg.dir
      env := #[("LEAN_PATH", some path.toString)]
    }

/-- Builds `AuditRH`, which imports and audits every module that imports the
RH dependencies (`proofGate` checks that it covers all of them). -/
@[default_target]
target rhGate pkg : Unit := do
  let some lib := pkg.toPackage.findLeanLib? `Legendre
    | error "Legendre proof library not found"
  let mods ← (← lib.modules.fetch).await
  let some audit := mods.find? (·.name == `AuditRH)
    | error "AuditRH not found"
  (← audit.leanArts.fetch).mapM fun _ => pure ()
