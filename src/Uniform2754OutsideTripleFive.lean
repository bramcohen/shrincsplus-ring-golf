import Uniform2754OutsideTripleParityCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
open Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- Normal activations giving a grant at the preceding slot. This cost
can ignore the repair entirely as soon as five helpers are prescribed. -/
def waive (m : ℕ) : ℚ := if 5 ≤ m then 1 else m/64
def heavy (m : ℕ) : ℕ := if 5 ≤ m then 1 else 0

theorem slot (m : ℕ) {b : ℚ} (h : 0 ≤ b) :
    b + waive m ≤ (13:ℚ)^heavy m * (b + grant m) := by
  have g := grantLower m
  unfold heavy waive
  by_cases a : 5 ≤ m
  · rw [if_pos a,if_pos a,pow_one]
    have t : (5:ℚ) ≤ m := by exact_mod_cast a
    linarith only [t,h,g]
  rw [if_neg a,if_neg a,pow_zero,one_mul]
  exact add_le_add le_rfl g

/-- Count disjoint groups within the word which supplies the helpers.
The preceding slot may belong to a different word. -/
theorem word {ι : Type} (s : Finset ι) (m : ι → ℕ) (b : ι → ℚ)
    (nn : ∀ i ∈ s,0 ≤ b i) {d : ℕ} (distinct : ∑ i ∈ s,m i ≤ d) :
    (∏ i ∈ s,(b i+waive (m i))) ≤
      (13:ℚ)^(d/5) * ∏ i ∈ s,(b i+grant (m i)) := by
  have h : ∑ i ∈ s,heavy (m i) ≤ d/5 := by
    rw [Nat.le_div_iff_mul_le (by decide),sum_mul]
    apply le_trans _ distinct
    exact sum_le_sum fun i _ => by unfold heavy; split <;> omega
  have pos (i : ι) (hi : i ∈ s) : 0 ≤ b i+waive (m i) :=
    add_nonneg (nn i hi) (by unfold waive; split <;> positivity)
  refine (prod_le_prod pos (fun i hi => slot (m i) (nn i hi))).trans ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
  exact prod_nonneg fun i hi => add_nonneg (nn i hi) ((by positivity : (0:ℚ) ≤ m i / 64).trans
    (grantLower (m i)))

#print axioms word
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
