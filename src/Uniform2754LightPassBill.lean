import Uniform2754LightSplitPrefix
import Uniform2754LightBillCeil

/-! UNTESTED. The bounded bill comparison applied to `splitPass`: the `splitPrice` bounds are asked only at the selected index
`j = min y (q-x-(k+n))` and the flag `if j = 0 then 0 else c`, for each active `n`. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightBillFold

/-- UNTESTED. `splitPass` bounded by a weighted sum of per-`n` ceilings of `splitPrice` at the selected index and flag. -/
theorem splitPass_le_cap (D R q k x y a c : Nat) (p T : Nat → Nat → Nat) (K : Lanes) (g : Nat → Nat) (cap : Nat)
    (h : ∀ n, n < q-k-x+1 →
      splitPrice q k x n (min y (q-x-(k+n))) p (T n) (K n) a (if min y (q-x-(k+n)) = 0 then 0 else c) ≤ g n)
    (hcap : k+x ≤ q → sumTo (fun n => D^(q-n) * R^(q-(k+n)) * g n) (q-k-x+1) ≤ cap)
    (hfirst : ¬ k+x ≤ q → D^q * R^(q-k) * g 0 ≤ cap) : splitPass D R q k x y a c p T K ≤ cap := by
  unfold splitPass
  by_cases hs : k+x ≤ q
  · rw [if_pos hs]
    exact bill_le_cap D R q k x _ g cap hs h (hcap hs)
  · rw [if_neg hs]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (h 0 (by omega))) (hfirst hs)

#print axioms splitPass_le_cap
end Uniform2754.LightPriceDigits
