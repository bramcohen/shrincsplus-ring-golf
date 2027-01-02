import Uniform2754ChainWarmProofTraceWildCore

namespace WarmCore.Token
open Lean Elab Term Meta
def asDigits : Nat → Expr → TermElabM (List Nat)
  | 0,_ => pure []
  | n+1,e => do
    unless e.isAppOfArity ``List.cons 3 do throwError "row is not a literal list"
    let some i ← getNatValue? e.getAppArgs[1]! | throwError "row element is not a numeral"
    return i :: (← asDigits n e.getAppArgs[2]!)

