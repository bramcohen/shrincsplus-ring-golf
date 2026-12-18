import Alias29Powers

namespace Alias29.Signing
open Alt131
set_option maxHeartbeats 1000000
noncomputable section

/-- Affine extension of an exact rational row. -/
def eval (f : ℚ → ℚ) (x : ℝ) : ℝ := (f 0 : ℝ) + ((f 1-f 0 : ℚ) : ℝ)*x

theorem branch_slopes :
    0 ≤ fresh 1 - fresh 0 ∧ 0 ≤ reused 1 - reused 0 := by decide +kernel

theorem affine_eval (u : ℚ) :
    eval fresh u = (fresh u : ℝ) ∧ eval reused u = (reused u : ℝ) := by
  unfold eval fresh reused
  push_cast
  constructor <;> ring

def retry (j : ℕ) (v u : ℝ) :=
  (ZR : ℝ)*((1-(acc : ℝ))*v+(acc : ℝ)*
    (((j : ℝ)*(6/Z3))*v+(avg : ℝ)*eval fresh u+
     ((j : ℝ)*(6/Z3)*(6/Z1)/512)*((z 15 : ℝ)*eval reused u)))

theorem mono_eval {f : ℚ → ℚ} {x y : ℝ} (hf : 0 ≤ f 1-f 0) (h : x ≤ y) :
    eval f x ≤ eval f y := by
  unfold eval
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by exact_mod_cast hf)) _

theorem mono_retry (j : ℕ) {x y u v : ℝ} (h : x ≤ y) (g : u ≤ v) :
    retry j x u ≤ retry j y v := by
  have a : 0 ≤ (acc : ℝ) := by exact_mod_cast mass.2.2.1.le
  have b : 0 ≤ 1-(acc : ℝ) := sub_nonneg.mpr (by exact_mod_cast mass.2.2.2.1.le)
  have c : 0 ≤ (ZR : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ ZR by decide +kernel)
  have d : 0 ≤ (avg : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ avg by decide +kernel)
  have e : 0 ≤ (z 15 : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ z 15 by decide +kernel)
  have h1 := mono_eval branch_slopes.1 g
  have h2 := mono_eval branch_slopes.2 g
  unfold retry
  gcongr

theorem retry_level {j : ℕ} (hj : j < 26) :
    retry j (Uq j) (Uq (j+1)) ≤ (Uq j : ℝ) := by
  rw [retry,(affine_eval (Uq (j+1))).1,(affine_eval (Uq (j+1))).2]
  have h := Rat.cast_le (K := ℝ) |>.mpr (exact_level j hj)
  unfold step at h
  push_cast at h
  exact h

/-- No unrolling of the 2^26 digest attempts is needed. Supply the
one-step conditional comparisons for any remaining fuel count. -/
structure RetryBound (V : ℕ → ℕ → ℝ) : Prop where
  empty : ∀ j ≤ 26, V 0 j ≤ 1
  cap : ∀ n, V n 26 ≤ 1
  next : ∀ n j, j < 26 → V (n+1) j ≤ retry j (V n j) (V n (j+1))

theorem retry_induction {V} (h : RetryBound V) (n j : ℕ) (hj : j ≤ 26) :
    V n j ≤ (Uq j : ℝ) := by
  have le1 : ∀ i ≤ 26, (1:ℝ) ≤ Uq i := fun i hi => by exact_mod_cast signs.2.1 i hi
  induction n generalizing j with
  | zero => exact (h.empty j hj).trans (le1 j hj)
  | succ n ih =>
    rcases hj.eq_or_lt with rfl|lt
    · exact (h.cap _).trans (le1 _ le_rfl)
    · exact (h.next n j lt).trans ((mono_retry j (ih j hj) (ih (j+1) lt)).trans (retry_level lt))

theorem sign_moment {V} (h : RetryBound V) (n : ℕ) :
    rate BUDGET_SIGN ^ (tree 3 + fee 3) * rate BUDGET_SIGN * V n 0 < (2:ℝ)^16 := by
  have h0 : rate BUDGET_SIGN ^ (tree 3 + fee 3) ≤ (z 0 : ℝ) := row_le 0 (by decide)
  have h1 := retry_induction h n 0 (by decide)
  have h2 : 0 ≤ (Uq 0 : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ Uq 0 by decide +kernel)
  have h3 : 0 ≤ (z 0 : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ z 0 by decide +kernel)
  have h4 : 0 ≤ rate BUDGET_SIGN := by unfold rate; positivity
  refine lt_of_le_of_lt ?_ (show (z 0 : ℝ)*ZR*Uq 0 < (2:ℝ)^16 by exact_mod_cast moment_lt)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul h0 rate_le h4 h3) h2)

theorem cutoff_markov {p : ℝ} (hp : p * rate BUDGET_SIGN ^ Cycles.cutoff ≤ (2:ℝ)^16) :
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 := by
  rw [cutoff_exact] at hp
  have h : p ≤ 1/(2:ℝ)^388 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^16 by positivity)).mp
    rw [mul_assoc, ← pow_add,one_mul];exact hp
  refine ⟨h,(mul_le_mul_of_nonneg_left h (by positivity)).trans ?_⟩
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]

theorem cutoff_finite {ι : Type} (S : Finset ι) (weight : ι → ℝ) (n : ι → ℕ)
    (h : ∀ i ∈ S, 0 ≤ weight i)
    (m : ∑ i ∈ S, weight i * rate BUDGET_SIGN ^ n i ≤ (2:ℝ)^16) :
    let p := ∑ i ∈ S, if Cycles.cutoff < n i then weight i else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 := by
  apply cutoff_markov
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) m
  intro i hi
  have hw := h i hi
  have hr : 1 ≤ rate BUDGET_SIGN := Real.one_le_rpow (by norm_num) (by positivity)
  split
  · rename_i lt
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr lt.le) hw
  · rw [zero_mul];exact mul_nonneg hw (pow_nonneg (zero_le_one.trans hr) _)

#print axioms retry_level
#print axioms sign_moment
#print axioms cutoff_finite
end
end Alias29.Signing
