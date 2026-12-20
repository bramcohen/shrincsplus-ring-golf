import Lean

open Lean

/-!
Standalone axiom auditor for compiled Lean 4 modules.

Usage:
  LEAN_PATH=".build:$LEAN_PATH" lake env lean --run tools/check_axioms.lean [--json OUT.jsonl] <Module1> [Module2 ...]

Checks every constant in `env.header.moduleData[idx.toNat]!.constNames` (including
auxiliary constants) using `Lean.collectAxioms`. Every declaration must depend only on
a subset of `[propext, Classical.choice, Quot.sound]`.

Exit codes:
  0  All checked declarations use only standard axioms.
  1  Usage error or module could not be loaded.
  2  One or more declarations depend on non-standard axioms (e.g. `sorryAx`,
     `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
-/

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def isAllowedAxiom (ax : Name) : Bool :=
  allowedAxioms.contains ax

private def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

private structure FlaggedDecl where
  decl : Name
  badAxioms : Array Name

private structure ModuleReport where
  moduleName : String
  constCount : Nat
  axioms : Array String
  flagged : Array FlaggedDecl

private def jsonEscape (s : String) : String :=
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | [] => acc
    | c :: rest =>
      let piece :=
        match c with
        | '"'  => "\\\""
        | '\\' => "\\\\"
        | '\n' => "\\n"
        | '\r' => "\\r"
        | '\t' => "\\t"
        | _    => String.singleton c
      go rest (acc ++ piece)
  go s.toList ""

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

private def jsonStrArray (xs : Array String) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map jsonStr) ++ "]"

private def moduleReportToJson (r : ModuleReport) : String :=
  let flaggedJson :=
    r.flagged.toList.map fun f =>
      let axs := (f.badAxioms.map Name.toString).qsort (· < ·)
      s!"\{\"decl\": {jsonStr f.decl.toString}, \"nonstandard_axioms\": {jsonStrArray axs}}"
  s!"\{\"module\": {jsonStr r.moduleName}, \"constants\": {r.constCount}, \"axioms\": {jsonStrArray r.axioms}, \"flagged_count\": {r.flagged.size}, \"flagged\": [{String.intercalate ", " flaggedJson}]}"

private def auditConstants (constNames : Array Name) : CoreM (Nat × Array String × Array FlaggedDecl) := do
  let mut count : Nat := 0
  let mut allAx : Std.HashSet String := {}
  let mut flagged : Array FlaggedDecl := #[]
  for constName in constNames do
    count := count + 1
    let axioms : Array Name ← Lean.collectAxioms constName
    let mut bad : Array Name := #[]
    for ax in axioms do
      allAx := allAx.insert ax.toString
      if !isAllowedAxiom ax then
        bad := bad.push ax
    if !bad.isEmpty then
      flagged := flagged.push { decl := constName, badAxioms := bad }
  return (count, allAx.toArray.qsort (· < ·), flagged)

private def checkModuleInEnv (env : Environment) (modStr : String) : IO ModuleReport := do
  let modName := parseModuleName modStr
  let some modIdx := env.getModuleIdx? modName
    | throw (IO.userError s!"module index not found for '{modStr}'")
  let modData := env.header.moduleData[modIdx.toNat]!
  let ctx : Core.Context := {
    fileName := "<check_axioms>"
    fileMap := FileMap.ofString ""
  }
  let state : Core.State := { env := env }
  let ((constCount, allAx, flagged), _) ← (auditConstants modData.constNames).toIO ctx state
  return {
    moduleName := modStr
    constCount := constCount
    axioms := allAx
    flagged := flagged
  }

private def parseArgs : List String → Option String → Array String → Except String (Option String × Array String)
  | [], jsonOut, mods =>
    if mods.isEmpty then
      .error "Usage: lake env lean --run tools/check_axioms.lean [--json OUT.jsonl] <Module1> [Module2 ...]"
    else
      .ok (jsonOut, mods)
  | "--json" :: path :: rest, _, mods => parseArgs rest (some path) mods
  | "--json" :: [], _, _ => .error "Missing path after --json"
  | arg :: rest, jsonOut, mods =>
    if arg.startsWith "--" then
      .error s!"Unknown flag: {arg}"
    else
      parseArgs rest jsonOut (mods.push arg)

def main (args : List String) : IO UInt32 := do
  let (jsonOut, modules) ←
    match parseArgs args none #[] with
    | .ok res => pure res
    | .error msg =>
      IO.eprintln msg
      return 1

  initSearchPath (← findSysroot)
  let buildDir := System.FilePath.mk ".build"
  if (← buildDir.pathExists) then
    let sp ← searchPathRef.get
    if !sp.contains buildDir then
      searchPathRef.set (buildDir :: sp)

  let imports := modules.map fun modStr => { module := parseModuleName modStr : Import }
  let env ←
    try
      importModules imports {}
    catch e =>
      IO.eprintln s!"ERROR loading modules: {e}"
      return 1

  let mut totalConsts : Nat := 0
  let mut totalFlagged : Nat := 0
  let mut jsonLines : Array String := #[]

  for modStr in modules do
    let rep ←
      try
        checkModuleInEnv env modStr
      catch e =>
        IO.eprintln s!"ERROR auditing {modStr}: {e}"
        return 1
    totalConsts := totalConsts + rep.constCount
    totalFlagged := totalFlagged + rep.flagged.size
    let status := if rep.flagged.isEmpty then "OK" else "FAIL"
    IO.println s!"[{status}] {rep.moduleName}: {rep.constCount} constants, {rep.flagged.size} flagged, axioms={rep.axioms.toList}"
    for f in rep.flagged do
      let badStrs := (f.badAxioms.map Name.toString).qsort (· < ·)
      IO.println s!"  FLAGGED {f.decl}: {badStrs.toList}"
    jsonLines := jsonLines.push (moduleReportToJson rep)

  if let some outPath := jsonOut then
    IO.FS.writeFile outPath (String.intercalate "\n" jsonLines.toList ++ "\n")

  IO.println s!"SUMMARY: {modules.size} module(s), {totalConsts} constant(s), {totalFlagged} flagged"
  return if totalFlagged == 0 then 0 else 2
