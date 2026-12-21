import Uniform2754LightMask
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

The step cost `costN` with the arrival digit outermost.  In `costN` the arrival multiplier `M` enters through
`billN q n M W s hb t = ∑ e, M (e + (q+1)*(n-e)) * W e (n-e) s hb t`, inside the sums over the age `s`, the outgoing bit
`hb` and the tag `t`.  Swapping the sums puts the early count `e` outermost:

`costN D R q k x n M W F = D^(q-n) R^(q-(k+n)) * ∑ e ≤ n, M (e + (q+1)*(n-e)) *
  (∑ s ≤ k+n, ∑ hb < 2, ∑ t < 4, W e (n-e) s hb t * F hb s (if s = k+n then 0 else t))`

(when `k+x+n ≤ q`, else `0`).  The inner sum `Gcost` is the table entry `W[k,i,g,d,n,e]` of an exact vector check once
`F` is a product-form continuation: it does not depend on the arrival digits, so `M` can be replaced by the vector
produced by the slot recurrence.  No `sorry`.
-/
namespace Uniform2754.LightCost
open Finset

/-- The weight of the early count `e` in the step: the tables `W` and the continuation `F` summed over age, outgoing
bit and tag. -/
def eWeight (k n : Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat) (F : Nat → Nat → Nat → Nat) (e : Nat) : Nat :=
  sumTo (fun s => sumTo (fun hb => sumTo (fun t =>
    W e (n - e) s hb t * F hb s (if s = k + n then 0 else t)) 4) 2) (k + n + 1)

theorem costN_by_e (D R q k x n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (F : Nat → Nat → Nat → Nat) :
    costN D R q k x n M W F =
      if k + x + n ≤ q then
        D ^ (q - n) * R ^ (q - (k + n)) *
          sumTo (fun e => M (e + (q + 1) * (n - e)) * eWeight k n W F e) (n + 1)
      else 0 := by
  unfold costN eWeight
  by_cases h : k + x + n ≤ q
  · rw [if_pos h, if_pos h]
    congr 1
    simp only [sumTo_eq_range, billN]
    have step : ∀ s hb t, (∑ e ∈ range (n + 1), M (e + (q + 1) * (n - e)) * W e (n - e) s hb t) *
        F hb s (if s = k + n then 0 else t) =
        ∑ e ∈ range (n + 1), M (e + (q + 1) * (n - e)) * (W e (n - e) s hb t *
          F hb s (if s = k + n then 0 else t)) := by
      intro s hb t
      rw [sum_mul]
      exact sum_congr rfl fun e _ => by ring
    simp only [step]
    calc ∑ s ∈ range (k + n + 1), ∑ hb ∈ range 2, ∑ t ∈ range 4, ∑ e ∈ range (n + 1),
          M (e + (q + 1) * (n - e)) * (W e (n - e) s hb t * F hb s (if s = k + n then 0 else t))
        = ∑ s ∈ range (k + n + 1), ∑ hb ∈ range 2, ∑ e ∈ range (n + 1), ∑ t ∈ range 4,
          M (e + (q + 1) * (n - e)) * (W e (n - e) s hb t * F hb s (if s = k + n then 0 else t)) :=
          sum_congr rfl fun s _ => sum_congr rfl fun hb _ => sum_comm
      _ = ∑ s ∈ range (k + n + 1), ∑ e ∈ range (n + 1), ∑ hb ∈ range 2, ∑ t ∈ range 4,
          M (e + (q + 1) * (n - e)) * (W e (n - e) s hb t * F hb s (if s = k + n then 0 else t)) :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ e ∈ range (n + 1), ∑ s ∈ range (k + n + 1), ∑ hb ∈ range 2, ∑ t ∈ range 4,
          M (e + (q + 1) * (n - e)) * (W e (n - e) s hb t * F hb s (if s = k + n then 0 else t)) :=
          sum_comm
      _ = ∑ e ∈ range (n + 1), M (e + (q + 1) * (n - e)) *
          ∑ s ∈ range (k + n + 1), ∑ hb ∈ range 2, ∑ t ∈ range 4,
            W e (n - e) s hb t * F hb s (if s = k + n then 0 else t) := by
          refine sum_congr rfl fun e _ => ?_
          simp only [mul_sum]
  · rw [if_neg h, if_neg h]

#print axioms costN_by_e
end Uniform2754.LightCost
