import Uniform2754LightRowPlan

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of `Uniform2754.LightRowPlan.check`
(amine: Uniform2754LightRowPlan): the 2,753 allowance `117578906000` is the argument `A`. `Rows`, `total`, `cap`, `cap_le`
are allowance-free and come from the imported `Uniform2754LightRowPlan`. -/
set_option autoImplicit false
namespace Uniform2754.LightRowPlan
open Uniform2754.LightCost

def checkAt (A : Nat) (a : Nat → Rows) :=
  decide (cap 3 (a 3) + sumTo (fun j => cap (3+j+1) (a (3+j+1))) 25 ≤ A)

#print axioms checkAt
end Uniform2754.LightRowPlan
