import Uniform2754HighSourceOrderedEventOrdPinBucket
import Uniform2754HighSourceOrderedEventOrdPinCombine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace Bucket
variable {α : Type} [DecidableEq α]
open ForestCert.Packed
set_option exponentiation.threshold 1024

def Covers (p : Plan α) (f : PinFlow α) (x s : ℕ) :=
  ∀ i ≤ 63, eval p f i * (s:ℝ) ≤ (field x i : ℝ)

variable {p : Plan α} {f g u : PinFlow α} {x y k s t : ℕ}

theorem product_le (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hxf : Covers p f x s) (hyg : Covers p g y t)
    (hm : ∀ i ≤ 63, ∑ j ∈ range (i+1), field x j * field y (i-j) ≤ field (x*y) i) :
    Covers p (f*g) (x*y) (s*t) := by
  intro i hi
  have h := hm i hi
  have hh : ∑ j ∈ range (i+1), (field x j : ℝ) * (field y (i-j) : ℝ) ≤
      (field (x*y) i : ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right (eval_mul p hf hg i) (by positivity : 0 ≤ ((s*t:ℕ):ℝ))).trans ?_
  refine le_trans ?_ hh
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact mul_le_mul (hxf j (hji.trans hi)) (hyg _ ((Nat.sub_le i j).trans hi))
    (mul_nonneg (eval_nn p hg _) (by positivity)) (by positivity)

theorem combined {keep bump limit i : ℕ}
    (hv : combine keep bump limit x y k ≠ 0)
    (hm : field keep i = 2^352-1) (hb : field bump i = 1) (hi : i ≤ 63)
    (hx : Small x) (hy : Small y) (hk : Small k)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hxf : Covers p f x (2^112)) (hyg : Covers p g y (2^112))
    (hku : Covers p u k (2^144)) :
    eval p (u*(f*g)) i * (↑(2^112:ℕ):ℝ) ≤
      (field (combine keep bump limit x y k) i : ℝ) := by
  have hfg := product_le hf hg hxf hyg (fun j hj => (mul_bounds hx hy hj).1)
  have h := product_le hu (mul_nonneg hf hg) hku hfg
    (fun j hj => by rw [mul_comm k]; exact three_lower hx hy hk hj) i hi
  rw [mul_comm k] at h
  have hh : (field (x*y*k) i : ℝ) ≤
      (field (combine keep bump limit x y k) i : ℝ) * (↑(2^256:ℕ):ℝ) := by
    exact_mod_cast rounded hv hm hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (↑(2^256:ℕ):ℝ))
  rw [mul_assoc,← Nat.cast_mul]
  exact h.trans hh

#print axioms combined
end Bucket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
