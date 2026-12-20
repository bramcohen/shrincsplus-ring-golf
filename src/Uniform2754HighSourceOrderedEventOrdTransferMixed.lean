import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A child with at least two incoming copies can receive all of them
from either parent or a positive number from each. After removing two
copies, the mixed sum is bounded by a power of the sum of the radii. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
variable {l r : ℝ}

theorem mixed_bound (hl : 0 ≤ l) (hr : 0 ≤ r) (n : ℕ) :
    ∑ i ∈ range (n+1), l^i*r^(n-i) ≤ (l+r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_zero,one_mul,Nat.sub_zero]
    have h : r^n ≤ (l+r)^n := pow_le_pow_left₀ hr (by linarith) _
    calc
      _ = l * (∑ i ∈ range (n+1), l^i*r^(n-i)) + r*r^n := by
        rw [mul_sum,pow_succ' r]
        refine congrArg (· + r*r^n) (sum_congr rfl fun i _ => ?_)
        rw [pow_succ',Nat.add_sub_add_right,mul_assoc]
      _ ≤ l*(l+r)^n + r*(l+r)^n :=
        add_le_add (mul_le_mul_of_nonneg_left ih hl) (mul_le_mul_of_nonneg_left h hr)
      _ = _ := by rw [← add_mul,← pow_succ']

theorem child_bound (hl : 0 ≤ l) (hr : 0 ≤ r) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    a*l^(n+1) + b*r^(n+1) + c*(∑ i ∈ range (n+1), l^i*r^(n-i)) ≤
      (a*l + b*r + c)*(l+r)^n := by
  rw [add_mul,add_mul,mul_assoc a,mul_assoc b,pow_succ' l,pow_succ' r]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl (by linarith) _) hl) ha)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (by linarith) _) hr) hb))
    (mul_le_mul_of_nonneg_left (mixed_bound hl hr n) hc)

theorem scaled_child {e q a b c v : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hq : e*(l+r) ≤ q) (hv : e*(a*l + b*r + c) ≤ v*q) (n : ℕ) :
    e^(n+1)*(a*l^(n+1) + b*r^(n+1) + c*(∑ i ∈ range (n+1), l^i*r^(n-i))) ≤
    v*q^(n+1) := by
  calc
    _ ≤ e^(n+1)*((a*l + b*r + c)*(l+r)^n) :=
      mul_le_mul_of_nonneg_left (child_bound hl hr ha hb hc n) (pow_nonneg he _)
    _ = e*(a*l + b*r + c)*(e*(l+r))^n := by rw [mul_pow,pow_succ]; ring
    _ ≤ v*q*q^n := mul_le_mul hv (pow_le_pow_left₀ (by positivity) hq _)
      (by positivity) ((by positivity : 0 ≤ e*(a*l + b*r + c)).trans hv)
    _ = _ := by rw [pow_succ',mul_assoc]

#print axioms scaled_child
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
