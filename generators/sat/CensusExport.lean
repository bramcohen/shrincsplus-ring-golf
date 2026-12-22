import Lean

/- Print packed row proposals from the existing, checked terminal frame definitions.
   This reads literal arguments only. The census proof checks the resulting prices. -/
open Lean Elab Command
namespace CensusExport

private def numeral (env : Environment) (x : Expr) : CommandElabM Nat := do
  let .ok e := Lean.Kernel.whnf env {} x | throwError "cannot reduce terminal integer"
  if e.isConstOf ``Nat.zero then return 0
  let some z := e.rawNatLit? | throwError "expected a terminal numeral"
  return z

elab "#census_frames " b:num c:num kind:ident name:ident : command => do
  let key ← resolveGlobalConstNoOverload name
  let env ← getEnv
  let some (.defnInfo decl) := env.find? key | throwError "expected a frame definition"
  let mut rows := decl.value
  repeat
    let .ok xs := Lean.Kernel.whnf env {} rows | throwError "cannot reduce terminal frames"
    if xs.isAppOf ``List.nil then break
    unless xs.isAppOfArity ``List.cons 3 do throwError "expected a list of frames"
    let entry := xs.getAppArgs[1]!.consumeMData
    let some fn := entry.getAppFn.constName? | throwError "expected a frame constructor"
    unless fn.getString! == kind.getId.getString! && entry.getAppNumArgs == 5 do
      throwError "unexpected frame constructor {fn} for {key}"
    let codes ← numeral env entry.getAppArgs[1]!
    let count ← numeral env entry.getAppArgs[2]!
    let prices ← numeral env entry.getAppArgs[3]!
    IO.println s!"CENSUS {b.getNat} {c.getNat} {kind.getId} {codes} {count} {prices}"
    rows := xs.getAppArgs[2]!
end CensusExport
