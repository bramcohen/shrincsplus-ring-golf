import Lean.Elab.Command
import Lean.Elab.ElabRules
import Lean.Parser.Extension

/-! Each grade adds k+e=n to the already checked lower grades.
The four commands generate the same per-entry proofs as the explicit banks.
No prices are imported from the generator. -/
namespace Uniform2754.NativeShell
open Lean Elab Command

private def emit (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error msg => throwError "shell parse failed {src}\n{msg}"

private def rates (n : Nat) (col : Option Nat) : CommandElabM Unit := do
  let mut arms := ""
  for k in [:n+1] do
    for j in [:2] do
      let i := j == 1
      let name := s!"a{k}x{j}"
      let value := match col with
        | some c => s!"headRateRow {c} {k} {n-k} {i}"
        | none => s!"sharedGroup 28 {k} {n-k} {j}"
      emit s!"def {name} := {value}"
      arms := arms ++ s!"  | {k},{i} => some {name}\n"
  let ty := match col with
    | some c => s!"Row {c}"
    | none => "Triple.Bundle 28"
  emit s!"def layer (k : ℕ) (i : Bool) : Option ({ty}) :=\n  match k,i with\n{arms}  | _,_ => none"

private def cells (n : Nat) (head : Bool) : CommandElabM Unit := do
  let mut arms := ""
  for k in [:n+1] do
    let d := n-k
    let name := s!"save{k}x{d}"
    let op := if head then "headPair H" else "memoRate G"
    emit s!"def {name} := {op} {k} {d}"
    let rhs := if head then s!"some ({name} i)" else s!"{name} i o j"
    arms := arms ++ s!"  | {k},{d} => {rhs}\n"
  if head then
    emit s!"def bank : HeadBank H := fun k i e =>\n  match k,e with\n{arms}  | k,e => prior k i e"
  else
    emit s!"def bank : Stored G where\n get k i d o j := match k,d with\n{arms}  | k,d => prior.get k i d o j"

elab "shellHeadRates" n:num c:num : command => rates n.getNat (some c.getNat)
elab "shellThirdRates" n:num : command => rates n.getNat none
elab "shellHeadCells" n:num : command => cells n.getNat true
elab "shellThirdCells" n:num : command => cells n.getNat false

end Uniform2754.NativeShell
