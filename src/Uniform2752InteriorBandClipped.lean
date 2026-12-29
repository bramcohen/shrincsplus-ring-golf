import Uniform2752InteriorBandWords
import Uniform2752InteriorBandValue

/-! Capping individual coefficients at one and allowing upward
rounding preserve the pointwise lower bound on an occupied set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem clipped {X : Type} (w : X → ℕ) (d : ℕ) (S : Finset X)
    (left : ℕ) (pos : 0 < left) (enough : left ≤ ∑ x ∈ S, w x)
    (c : Finset X → ℚ)
    (cap : ∀ J ∈ supports d S, min 1 ((mass w d J : ℚ) / left^d) ≤ c J) :
    1 ≤ ∑ J ∈ supports d S, c J := by
  have total : (left : ℚ)^d ≤ ∑ J ∈ supports d S, (mass w d J : ℚ) := by
    have h := Nat.pow_le_pow_left enough d
    rw [sum_mass w d S] at h
    exact_mod_cast h
  by_cases h : ∃ J ∈ supports d S, 1 ≤ c J
  · obtain ⟨J,hJ,hc⟩ := h
    exact hc.trans (single_le_sum (f := c) (fun K hk =>
      (le_min (by norm_num) (by positivity)).trans (cap K hk)) hJ)
  push Not at h
  calc
    1 ≤ ∑ J ∈ supports d S, (mass w d J : ℚ) / left^d := by
      rw [← sum_div,le_div_iff₀ (by positivity),one_mul]
      exact total
    _ ≤ _ := sum_le_sum fun J hj =>
      (min_le_iff.mp (cap J hj)).resolve_left (not_le.mpr (h J hj))

open Uniform2752InteriorBandValue

theorem rounded (n u b : ℕ) (hu : 0 < u) (hb : 0 < b) :
    min 1 ((n : ℚ) / b) ≤ (↑(min u (cdiv (n*u) b)) : ℚ) / u := by
  have h : n*u ≤ cdiv (n*u) b * b := by
    have h := Nat.mod_lt (n*u + b - 1) hb
    have e := Nat.mod_add_div (n*u + b - 1) b
    unfold cdiv
    rw [Nat.mul_comm b _] at e
    omega
  rw [Nat.cast_min,le_div_iff₀ (by positivity),min_mul_of_nonneg _ _ (by positivity),one_mul]
  refine min_le_min le_rfl ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast h

#print axioms rounded
#print axioms clipped
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
