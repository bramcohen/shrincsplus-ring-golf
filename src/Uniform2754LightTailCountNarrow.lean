import Uniform2754LightTailCountSupport
import Uniform2754LightWildSuffixShared

/-! UNTESTED. The data demanded by `wildSuffix_shared` for stages two to six narrowed to the finite retained domain of `barePrefix`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. `bareCell` at stages two to six from menu, lanes and counts agreeing on the finite domain. -/
theorem bareCell_domain_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b x : Nat) (hb : b < 7)
    (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b)
    (hc : ∀ y, y < q+1-k-x → ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-x-y →
      ∀ e, e < (if z == 0 then 1 else 2) → ∀ n f, d.counts b x y z c e n f = d'.counts b x y z c e n f) :
    bareCell q i k d b x = bareCell q i k d' b x := by
  unfold bareCell
  rw [if_neg (by omega), if_neg (by omega), hm, hl]
  exact barePrefix_congr _ _ q k x _ _ _ _ (hc)

/-- UNTESTED. The suffix sum from the finite domain data on the range. -/
theorem bareSum_domain_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (b m n : Nat) (hb : b < 7)
    (hm : d.menu b = d'.menu b) (hl : d.lanes b = d'.lanes b)
    (hc : ∀ j, j < n → ∀ y, y < q+1-k-(m+j) → ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-(m+j)-y →
      ∀ e, e < (if z == 0 then 1 else 2) → ∀ n' f, d.counts b (m+j) y z c e n' f = d'.counts b (m+j) y z c e n' f) :
    sumTo (fun j => bareCell q i k d b (m+j)) n = sumTo (fun j => bareCell q i k d' b (m+j)) n :=
  sumTo_congr_lt _ _ n fun j hj => bareCell_domain_eq q i k d d' b (m+j) hb hm hl (hc j hj)

#print axioms bareCell_domain_eq
#print axioms bareSum_domain_eq

end Uniform2754.LightNumericBill
