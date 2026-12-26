import Lean

/-! Evaluate closed natural-number proposals once during elaboration.
The resulting array only caches numerals. The price proofs independently
check the proposals using kernel reduction. -/
namespace Uniform2754.WarmNumerals
open Lean Elab Term

elab "warmArray% " size:num f:term : term => do
  let nat := Lean.mkConst ``Nat
  let fn ← elabTermEnsuringType f (some (← mkArrow nat nat))
  synthesizeSyntheticMVarsNoPostponing
  let fn ← instantiateMVars fn
  if fn.hasFVar || fn.hasMVar then
    throwError "expected a closed function from Nat to Nat"
  let env ← getEnv
  let mut values := #[]
  for i in [:size.getNat] do
    let expr := mkApp fn (mkRawNatLit i)
    let .ok (.lit (.natVal n)) := Kernel.whnf env {} (mkApp2 (Lean.mkConst ``Nat.add) expr (mkRawNatLit 0))
      | throwError "could not reduce entry {i} to a numeral"
    values := values.push (mkRawNatLit n)
  Meta.mkArrayLit nat values.toList

end Uniform2754.WarmNumerals
