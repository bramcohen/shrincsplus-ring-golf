import Uniform2754IncompleteRowsSound
import Mathlib.Analysis.MeanInequalities

namespace Uniform2754.IncompleteRows
open Finset NNReal
noncomputable section
variable {ι : Type*} (s : Finset ι) {d n : ℕ}

private theorem weightedPower (x : ℝ≥0) (a d : ℕ) (hd : 0 < d) :
    (x ^ ((a:ℝ)/d)) ^ d = x ^ a := by
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, div_mul_cancel₀ _ (by positivity),
    NNReal.rpow_natCast]

private theorem weightedSum (x y z : ι → ℝ≥0) (hn : 0 < n) (hd : n < d)
    (h : ∀ i ∈ s, x i ^ d ≤ y i ^ (d-n) * z i ^ n) :
    (∑ i ∈ s, x i) ^ d ≤ (∑ i ∈ s, y i) ^ (d-n) * (∑ i ∈ s, z i) ^ n := by
  have ha : 0 < d-n := by omega
  have hp : 0 < d := by omega
  have conj : Real.HolderConjugate ((d:ℝ)/↑(d-n)) ((d:ℝ)/n) := by
    rw [Real.holderConjugate_iff, inv_div, inv_div, ← add_div, ← Nat.cast_add,
      Nat.sub_add_cancel hd.le, div_self (by positivity), one_lt_div (by positivity)]
    exact ⟨by exact_mod_cast (show d-n < d by omega), rfl⟩
  have inv (a : ℕ) (u : 0 < a) (v : ℝ≥0) :
      (v ^ ((a:ℝ)/d)) ^ ((d:ℝ)/a) = v := by
    rw [← NNReal.rpow_mul, div_mul_div_cancel₀ (by positivity), div_self (by positivity),
      NNReal.rpow_one]
  have bound := NNReal.inner_le_Lp_mul_Lq s (fun i => y i ^ ((↑(d-n):ℝ)/d))
    (fun i => z i ^ ((n:ℝ)/d)) conj
  simp only [inv _ ha, inv _ hn, one_div, inv_div] at bound
  rw [← weightedPower (∑ i ∈ s, y i) (d-n) d hp, ← weightedPower (∑ i ∈ s, z i) n d hp,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) (le_trans (sum_le_sum ?_) bound)
  intro i hi
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [mul_pow, weightedPower _ _ _ hp, weightedPower _ _ _ hp]
  exact h i hi

/-- The unrounded power relation is closed under finite sums, including
the lower endpoint. This form can be used recursively inside a fold. -/
theorem powerSum (x y z : ι → ℚ≥0) (hd : n < d)
    (h : ∀ i ∈ s, x i ^ d ≤ y i ^ (d-n) * z i ^ n) :
    (∑ i ∈ s, x i) ^ d ≤ (∑ i ∈ s, y i) ^ (d-n) * (∑ i ∈ s, z i) ^ n := by
  by_cases zero : n = 0
  · subst n
    simp only [tsub_zero,pow_zero,mul_one] at h ⊢
    exact pow_le_pow_left₀ (by positivity) (sum_le_sum fun i hi =>
      le_of_pow_le_pow_left₀ hd.ne' (by positivity) (h i hi)) _
  let c := NNRat.castHom ℝ≥0
  have w := weightedSum s (fun i => c (x i)) (fun i => c (y i)) (fun i => c (z i))
    (by omega : 0 < n) hd (by
      intro i hi
      rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
      exact NNRat.cast_le.mpr (h i hi))
  rw [← map_sum, ← map_sum, ← map_sum, ← map_pow, ← map_pow, ← map_pow, ← map_mul] at w
  exact NNRat.cast_le.mp w

/-- Positive assignment sums can be interpolated before table evaluation.
Only the two endpoint sums need upper bounds. -/
theorem interpolate (R : Roots) (x y z : ι → ℚ≥0) (hd : n < d)
    (h : ∀ i ∈ s, x i ^ d ≤ y i ^ (d-n) * z i ^ n)
    {Y Z : ℚ≥0} (hy : ∑ i ∈ s, y i ≤ Y) (hz : ∑ i ∈ s, z i ≤ Z) :
    ∑ i ∈ s, x i ≤ if n = 0 then Y else R.up d (Y ^ (d-n) * Z ^ n) := by
  have hp : 0 < d := by omega
  split
  · subst n
    refine le_trans (sum_le_sum fun i hi => ?_) hy
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    simpa using h i hi
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  refine le_trans ?_ (R.sound _ _ hp)
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hy (d-n))
    (pow_le_pow_left₀ (by positivity) hz n) (by positivity) (by positivity))
  exact powerSum s x y z hd h

def lowerNode (r : ℕ) := if r < 4 then 4 else if r < 8 then 6 else 7
def upperNode (r : ℕ) := if r < 4 then 6 else if r < 8 then 7 else 8

theorem suffixChord (R : Roots) {r : ℕ} (hr : 2 ≤ r)
    (x : ι → ℚ≥0) (u : ℕ → ι → ℚ≥0) (bill : ℕ → ℚ≥0)
    (cost : ∀ e, ∑ i ∈ s, u e i ≤ bill e)
    (term : ∀ i ∈ s,
      let l := lowerNode r
      let b := upperNode r
      let k := 8*(r-1)-r*l
      let m := r*(b-l)
      x i ^ m ≤ u l i ^ (m-k) * u b i ^ k) :
    ∑ i ∈ s, x i ≤ chord R r bill := by
  have gap : 8*(r-1)-r*lowerNode r < r*(upperNode r-lowerNode r) := by
    unfold lowerNode upperNode
    split_ifs <;> norm_num <;> omega
  rw [chord, if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1)]
  exact interpolate s R x _ _ gap term (cost _) (cost _)

#print axioms suffixChord
end
end Uniform2754.IncompleteRows
