import Uniform2754ChainWarmProofTraceWildCore

namespace WarmCore.Token
open Lean Elab Term Meta
def asDigits : Nat → Expr → TermElabM (List Nat)
  | 0,_ => pure []
  | n+1,e => do
    unless e.isAppOfArity ``List.cons 3 do throwError "row is not a literal list"
    let some i ← getNatValue? e.getAppArgs[1]! | throwError "row element is not a numeral"
    return i :: (← asDigits n e.getAppArgs[2]!)

elab "warmReuse " v:ident q:num n:num r:num : term => do
  let id ← resolveGlobalConstNoOverload v
  let some value := (← getConstInfo id).value? | throwError "row is unavailable"
  unless value.isAppOfArity ``Proposal.fromList 1 do throwError "expected a quoted row"
  let xs ← asDigits (n.getNat+1) value.appArg!
  return mkNatLit (lane (Proposal.fromList xs) q.getNat n.getNat (2^r.getNat))
