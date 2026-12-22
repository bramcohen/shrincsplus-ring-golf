import Uniform2754LightInitCounts
import Uniform2754LightPooledCounts
import Uniform2754LightWildPrefix

/-! UNTESTED. `barePrefix` reads the counts only on the finite retained ranges: `y < q+1-k-x`, `c < 1` for `y = 0` else `c < 2`, and inside
`bareDigit` the domain `z < q+1-k-x-y`, `d < 1` for `z = 0` else `d < 2`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

/-- UNTESTED. `retainedSum` depends on its summand only on the retained ranges. -/
theorem retainedSum_congr (q k x : Nat) (v v' : Nat → Nat → Nat → Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      v y a c = v' y a c) : retainedSum q k x v = retainedSum q k x v' := by
  unfold retainedSum
  apply sumTo_congr_lt
  intro y hy
  apply sumTo_congr_lt
  intro a ha
  apply sumTo_congr_lt
  intro c hc
  exact h y hy a ha c hc

/-- UNTESTED. `barePrefix` from count agreement on the finite retained domain. -/
theorem barePrefix_congr (D R q k x : Nat) (T T' : Counts) (p : Nat → Nat → Nat) (K : Lanes)
    (h : ∀ y, y < q+1-k-x → ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < q+1-k-x-y →
      ∀ d, d < (if z == 0 then 1 else 2) → ∀ n e, T y z c d n e = T' y z c d n e) :
    barePrefix D R q k x T p K = barePrefix D R q k x T' p K := by
  unfold barePrefix
  apply retainedSum_congr
  intro y hy a ha c hc
  have e : bareDigit q k x T y c = bareDigit q k x T' y c :=
    funext fun n => funext fun e => bareDigit_congr q k x T T' y c n e fun z hz d hd => h y hy c hc z hz d hd n e
  rw [e]

#print axioms retainedSum_congr
#print axioms barePrefix_congr

end Uniform2754.LightPriceDigits
