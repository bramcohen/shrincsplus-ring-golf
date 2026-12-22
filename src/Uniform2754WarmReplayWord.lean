import Lean
namespace Uniform2754.WarmWords
open Lean Elab Term
/-- Propose a literal for a closed expression. Consumers check the result
against the original expression with a separate equality proof. -/
elab "replayWord% " t:term : term => do
  let e ← elabTermEnsuringType t (some (Lean.mkConst ``Int))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then throwError "expected a closed integer"
  let env ← getEnv
  let .ok i := Kernel.whnf env {} e | throwError "could not reduce integer"
  if !i.isAppOf ``Int.ofNat && !i.isAppOf ``Int.negSucc then throwError "could not read sign"
  let .ok (.lit (.natVal n)) := Kernel.whnf env {} (mkApp2 (Lean.mkConst ``Nat.add) i.appArg! (mkRawNatLit 0))
    | throwError "could not reduce magnitude"
  return mkApp i.appFn! (mkRawNatLit n)
end Uniform2754.WarmWords
