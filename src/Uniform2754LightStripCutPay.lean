import Uniform2754LightCapBlock
import Uniform2754LightStripFree
import Uniform2754LightFitStripSum

/-! UNTESTED. The direct amount over the original range `q+1` bounded by a prefix and only the remaining high `k` wild terms: the sum splits at `m`, the
prefix terms use their own ceilings, and the terms past `m` with zero wild contribute nothing. For the warm receipt consumer. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. A sum over `q+1` terms is at most the prefix ceiling total plus the ceilings of the wild terms past `m`. -/
theorem sumTo_prefix_wild_le (f c : Nat → Nat) (wild : Nat → Prop) [DecidablePred wild] (q m : Nat) (hm : m ≤ q+1)
    (hpre : ∀ k, k < m → f k ≤ c k) (hzero : ∀ k, m ≤ k → k < q+1 → ¬ wild k → f k = 0)
    (hwild : ∀ k, m ≤ k → k < q+1 → wild k → f k ≤ c k) :
    sumTo f (q+1) ≤ sumTo c m + sumTo (fun j => if wild (m+j) then c (m+j) else 0) (q+1-m) := by
  have e : q+1 = m + (q+1-m) := by omega
  have hs := sumTo_add_split f m (q+1-m)
  rw [← e] at hs
  rw [hs]
  apply Nat.add_le_add
  · exact sumTo_le_sumTo f c m hpre
  · apply sumTo_le_sumTo
    intro j hj
    show f (m+j) ≤ if wild (m+j) then c (m+j) else 0
    by_cases hw : wild (m+j)
    · rw [if_pos hw]
      exact hwild (m+j) (by omega) (by omega) hw
    · rw [if_neg hw]
      exact Nat.le_of_eq (hzero (m+j) (by omega) (by omega) hw)

/-- UNTESTED. With a cap on the prefix and on the wild terms, the whole amount is at most the sum of the caps. -/
theorem sumTo_prefix_wild_cap (f c : Nat → Nat) (wild : Nat → Prop) [DecidablePred wild] (q m cap1 cap2 : Nat) (hm : m ≤ q+1)
    (hpre : ∀ k, k < m → f k ≤ c k) (hzero : ∀ k, m ≤ k → k < q+1 → ¬ wild k → f k = 0)
    (hwild : ∀ k, m ≤ k → k < q+1 → wild k → f k ≤ c k)
    (h1 : sumTo c m ≤ cap1) (h2 : sumTo (fun j => if wild (m+j) then c (m+j) else 0) (q+1-m) ≤ cap2) :
    sumTo f (q+1) ≤ cap1 + cap2 :=
  Nat.le_trans (sumTo_prefix_wild_le f c wild q m hm hpre hzero hwild) (Nat.add_le_add h1 h2)

#print axioms sumTo_prefix_wild_le
#print axioms sumTo_prefix_wild_cap
end Uniform2754.LightNumericBill
