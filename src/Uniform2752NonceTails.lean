import Uniform2752NonceExp

/-! Iterate over the exposure order or backwards through the independent rows. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

open Real
variable {Z : Type} [Fintype Z]

theorem collisionTail (X : ℕ → Z → ℝ) (b : ℕ → ℝ) (n : ℕ) (event : Z → Prop)
    (init : ∀ z, X 0 z = 0)
    (small : ∀ i < n, ∀ z, X (i+1) z - X i z ≤ 1/2)
    (sq : ∀ i < n, ∀ z, (X (i+1) z - X i z)^2 ≤ (b i)^2)
    (center : ∀ i < n, (∑ z, exp (X i z) * (X (i+1) z - X i z)) = 0)
    (budget : (∑ i ∈ range n, 2*(b i)^2) ≤ 8)
    (high : ∀ z, event z → 65536 ≤ X n z) :
    ((univ.filter event).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095 := by
  have loop (j : ℕ) (hj : j ≤ n) :
      (∑ z, exp (X j z)) ≤ Fintype.card Z * exp (∑ i ∈ range j, 2*(b i)^2) := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      have h : j < n := hj
      rw [sum_range_succ, exp_add, ← mul_assoc]
      exact (momentStep _ _ (b j) (small j h) (sq j h) (center j h)).trans
        (mul_le_mul_of_nonneg_right (ih h.le) (exp_pos _).le)
  apply expCount (X n) 8
  · exact (loop n le_rfl).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr budget) (Nat.cast_nonneg _))
  · intro z hz
    exact le_trans (by norm_num : (8:ℝ) + (4095:ℕ) ≤ 65536) (high z hz)

def rate (j : ℕ) : ℝ := (65/64)^j / 256

theorem rateSmall {j : ℕ} (hj : j ≤ 15) : rate j ≤ 1/128 := by
  have h : (65/64 : ℝ)^j ≤ (65/64 : ℝ)^15 :=
    pow_le_pow_right₀ (by norm_num) hj
  unfold rate
  linarith

theorem preimageTail (X : ℕ → Z → ℕ) (k : ℕ) (hk : k ≤ 15)
    (init : ∀ z, X 0 z = 1)
    (step : ∀ i < k, ∀ t : ℝ, 0 ≤ t → t ≤ 1/128 →
      (∑ z, exp (t * X (i+1) z)) ≤
        ∑ z, exp ((1+1/2^56)*(exp t-1) * X i z)) :
    ((univ.filter (fun z => 2^20 < X k z)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095 := by
  have loop (i : ℕ) (hi : i ≤ k) (j : ℕ) (e : i+j = k) :
      (∑ z, exp (rate j * X i z)) ≤ Fintype.card Z * exp (rate k) := by
    induction i generalizing j with
    | zero =>
      have eq : j = k := by omega
      simp [init, eq]
    | succ i ih =>
      have lo : 0 ≤ rate j := by unfold rate; positivity
      have up := rateSmall (show j ≤ 15 by omega)
      refine (step i hi (rate j) lo up).trans ?_
      refine le_trans ?_ (ih (by omega) (j+1) (by omega))
      refine sum_le_sum fun z _ => exp_le_exp.mpr ?_
      have r : rate (j+1) = 65/64 * rate j := by unfold rate; rw [pow_succ]; ring
      rw [r]
      exact mul_le_mul_of_nonneg_right (peelRate lo up) (Nat.cast_nonneg _)
  rw [← filter_congr_decidable univ (fun z => 2^20 < X k z)
    (fun z => Classical.propDecidable (2^20 < X k z))]
  apply expCount (fun z => rate 0 * X k z) (rate k) 4095
    (fun z => 2^20 < X k z) (loop k le_rfl 0 (by omega))
  intro z hz
  have h : (2:ℝ)^20 ≤ X k z := by exact_mod_cast hz.le
  have r : rate 0 = 1/256 := by norm_num [rate]
  rw [r]
  linarith [rateSmall hk]

theorem occupancyTail (X : Z → ℕ)
    (moment : (∑ z, exp (X z)) ≤ Fintype.card Z * exp 6) :
    ((univ.filter (fun z => 2048 < X z)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^2042 := by
  rw [← filter_congr_decidable univ (fun z => 2048 < X z)
    (fun z => Classical.propDecidable (2048 < X z))]
  apply expCount (fun z => X z) 6 2042 (fun z => 2048 < X z) moment
  intro z hz
  exact_mod_cast (show 6 + 2042 ≤ X z by omega)

#print axioms collisionTail
#print axioms rateSmall
#print axioms preimageTail
#print axioms occupancyTail
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
