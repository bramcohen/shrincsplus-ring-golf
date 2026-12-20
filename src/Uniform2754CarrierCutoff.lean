import Uniform2754CarrierDerivative

/-! A target of load L needs only input coefficients supported at load
at most L. Fixed coordinates such as old a or the diagonal exponent
are counted in d. -/
namespace Uniform2754.CarrierDerivative
open Finset
noncomputable section

def restrictLoad (L d : ℕ) (p : ℕ → ℕ → ℚ) (i b : ℕ) :=
  if i+d+b ≤ L then p i b else 0

theorem mix_congr {a l y d L : ℕ} {p q : ℕ → ℕ → ℚ}
    (w : ℕ → ℚ) (rate : ℚ)
    (fits : a+d+y+l ≤ L)
    (same : ∀ i b, i+d+b ≤ L → p i b = q i b) :
    diff l (mix rate a w p) y = diff l (mix rate a w q) y := by
  rw [contract,contract]
  refine sum_congr rfl fun i hi => sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  simp only [mem_range] at hi
  rw [same i (y+(l+r)) (by omega)]

theorem mix_cutoff (a l y d L : ℕ) (p : ℕ → ℕ → ℚ)
    (w : ℕ → ℚ) (rate : ℚ) (fits : a+d+y+l ≤ L) :
    diff l (mix rate a w (restrictLoad L d p)) y = diff l (mix rate a w p) y := by
  refine mix_congr (d := d) (L := L) w rate fits ?_
  intro i b h
  rw [restrictLoad,if_pos h]

theorem slot_cutoff (a d y e v : ℕ) (s : Finset ℕ) (p : ℕ → ℕ → ℚ)
    (w z : ℕ → ℚ) (rate : ℚ)
    (returns : ∀ l ∈ s, l ≤ e+v) :
    (∑ l ∈ s, z l * diff l (mix rate a w (restrictLoad (a+e+v+d+y) d p)) y) =
      ∑ l ∈ s, z l * diff l (mix rate a w p) y := by
  refine sum_congr rfl fun l hl => ?_
  rw [mix_cutoff _ _ _ _ _ _ _ _ (by have := returns l hl; omega)]

#print axioms slot_cutoff
end
end Uniform2754.CarrierDerivative
