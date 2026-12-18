import Uniform2754ChainWarmProofTracePacketCore
import Uniform2754ChainWarmProofTraceWildReuse
namespace WarmCore.Packet
open Lean Elab Term Meta
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

elab "warmPacked " v:ident q:num n:num z:num : term => do
  let id ← resolveGlobalConstNoOverload v
  let some value := (← getConstInfo id).value? | throwError "row is unavailable"
  unless value.isAppOfArity ``Proposal.fromList 1 do throwError "expected a quoted row"
  let xs ← Token.asDigits (n.getNat+1) value.appArg!
  let ys := xs.map (fun x => Lean.mkNatLit (if z.getNat == 0 then bound x q.getNat else join x q.getNat))
  let values ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) ys
  return Lean.mkApp (Lean.mkConst ``Proposal.fromList) values

def price (D : Sheet) (i : Nat) := D (i/10) (i%10)

def passCached (l : Nat) (a b : Sheet) (len x value : Nat) :=
  decide (inner (price a) x len + 2^500 ≤ Token.large) &&
  fee l (inner (price b) x len) == value
