import Uniform2754LightSplitCut
import Uniform2754LightFitStripSum

/-! UNTESTED. `splitDot` bounded by a sum of per-index product ceilings, with the active list used exactly once, and the empty and singleton cases. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

/-- UNTESTED. `splitDot` over the active entries is at most the sum of `count * ceiling` over the nonzero counts. -/
theorem splitDot_active_cap (T f F : Nat → Nat) (m cap : Nat) (h : ∀ e, e < m → T e ≠ 0 → f e ≤ F e)
    (hcap : sumTo (fun e => if T e = 0 then 0 else T e * F e) m ≤ cap) :
    splitDot f (activeSplits T m) ≤ cap := by
  rw [splitDot_eq]
  refine Nat.le_trans (sumTo_le_sumTo _ _ m ?_) hcap
  intro e he
  by_cases hz : T e = 0
  · simp [hz]
  · simp only [hz, if_false]
    exact Nat.mul_le_mul_left _ (h e he hz)

/-- UNTESTED. The empty list gives zero. -/
theorem splitDot_nil (f : Nat → Nat) : splitDot f [] = 0 := rfl

/-- UNTESTED. A singleton list gives its value times the function at its index. -/
theorem splitDot_single (f : Nat → Nat) (e v : Nat) : splitDot f [(e, v)] = v * f e := by
  simp [splitDot]

/-- UNTESTED. A singleton list is bounded by one product ceiling. -/
theorem splitDot_single_le (f : Nat → Nat) (e v F cap : Nat) (h : f e ≤ F) (hcap : v * F ≤ cap) :
    splitDot f [(e, v)] ≤ cap := by
  rw [splitDot_single]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) hcap

#print axioms splitDot_active_cap
#print axioms splitDot_single_le
end Uniform2754.LightPriceDigits
