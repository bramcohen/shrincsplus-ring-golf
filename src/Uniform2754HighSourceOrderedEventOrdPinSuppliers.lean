import Uniform2754HighSourceOrderedEventOrdPinDelannoy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt

/-! The two suppliers of a site may have different geometric rates.
One supplier can serve all copies, or both receive a nonempty interval
of the ordered copies. After the second copy the sum of the two rates
bounds the growth, even with arbitrary nonnegative leading weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Requests
open Finset
noncomputable section

variable {l r e q a b c : ℝ}

def splits (l r : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), l^i * r^(n-i)

theorem splits_le (hl : 0 ≤ l) (hr : 0 ≤ r) (n : ℕ) :
    splits l r n ≤ (l+r)^n := by
  rw [add_pow]
  refine sum_le_sum fun i hi => ?_
  have hc : 1 ≤ n.choose i := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hc)

def serve (a b c l r : ℝ) (n : ℕ) :=
  a * l^(n+1) + b * r^(n+1) + c * splits l r n

theorem serve_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (n : ℕ) :
    serve a b c l r n ≤ (a*l+b*r+c) * (l+r)^n := by
  have h1 := pow_le_pow_left₀ hl (le_add_of_nonneg_right hr : l ≤ l+r) n
  have h2 := pow_le_pow_left₀ hr (le_add_of_nonneg_left hl : r ≤ l+r) n
  rw [serve,pow_succ',pow_succ',← mul_assoc,← mul_assoc b,add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hl))
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hr)))
    (mul_le_mul_of_nonneg_left (splits_le hl hr n) hc)

/-- If e is the per-copy bearing and q the offered ratio, it suffices
to check the transition for exactly two copies. -/
theorem serve_price {p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (he : 0 ≤ e) (hq : e * (l+r) ≤ q)
    (hp : e * (a*l+b*r+c) ≤ p*q) (n : ℕ) :
    e^(n+1) * serve a b c l r n ≤ p * q^(n+1) := by
  calc
    _ ≤ e^(n+1) * ((a*l+b*r+c) * (l+r)^n) :=
      mul_le_mul_of_nonneg_left (serve_le ha hb hc hl hr n) (by positivity)
    _ = e * (a*l+b*r+c) * (e*(l+r))^n := by rw [mul_pow]; ring
    _ ≤ p*q*q^n := mul_le_mul hp (pow_le_pow_left₀ (by positivity) hq n)
      (by positivity) (le_trans (by positivity) hp)
    _ = _ := by ring

def radius (q : ℝ) := q + Real.sqrt (q + q^2)

theorem radius_ok (hq : 0 ≤ q) :
    2*q ≤ radius q ∧ q * (2 * radius q + 1) ≤ (radius q)^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ q + q^2 by positivity)
  have hn := Real.sqrt_nonneg (q + q^2)
  unfold radius
  constructor <;> nlinarith

theorem paid_both (hq : 0 < q) (k l : ℕ) :
    copies q (k+1) (l+1) / q ≤ (1+2*q) * (radius q)^(k+l) := by
  obtain ⟨hr,hs⟩ := radius_ok hq.le
  apply (div_le_iff₀ hq).mpr
  exact (both hq.le hr hs k l).trans (le_of_eq (by ring))

#print axioms paid_both
#print axioms serve_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Requests
