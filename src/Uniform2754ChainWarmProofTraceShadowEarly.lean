import Uniform2754ChainWarmProofTraceShadowCompare

namespace WarmCore.Intake.Shadow
open Finset

variable {σ : Type} (N base : ℕ) (src : ℕ → ℕ → σ) (K : σ → ℕ → ℚ)
  (hz : ∀ c C d, c ≠ 0 ∨ C ≠ 0 ∨ d ≠ 0 → K (src c C) d = 0)

include hz

theorem early_plane (ρ : ℚ) (U v r : ℕ) :
    agePlane N base src ρ K U v r =
      if v = U then K (src 0 0) 0 * headEntry 0 0 0 0 ρ 0 r else 0 := by
  unfold agePlane
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
    intro c _ hc
    simp [hz c _ _ (Or.inl hc)])]
  simp only [min_eq_left (show 0 ≤ 1 by decide), Nat.zero_sub, zero_add, sum_range_one]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
    intro d _ hd
    simp [hz 0 0 d (Or.inr (Or.inr hd))])]
  simp

theorem early_age (ρ : ℚ) (m u : ℕ) :
    ageY N base src ρ K (m+u) m =
      if u = 0 then K (src 0 0) 0 * AgeTerm.diagonal ρ m else 0 := by
  simp only [ageY, early_plane N base src K hz]
  rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)) (by
    intro v hv he
    simp only [mem_range] at hv
    rw [if_neg (show v ≠ m+u by omega), zero_mul])]
  simp [headEntry]

omit hz

theorem early_factor {a m : ℕ} (ha : 0 < a) (b : ℕ) (hm : m ≤ 9) (x : ℚ) :
    x * AgeTerm.diagonal ((b : ℚ)/a) m =
      x * (↑(a^(9-m) * AgePoly.multiplier b m : ℕ) : ℚ) /
        ↑(a^9 * Nat.factorial 9 : ℕ) := by
  have h := AgeTerm.diagonal_scale hm 0 x a b (by exact_mod_cast ha.ne')
  rw [pow_zero, div_one, zero_add] at h
  rw [h, AgePoly.multiplier_eq b m hm]
  push_cast
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have eq : (a : ℚ)^9 = (a : ℚ)^(9-m) * (a : ℚ)^m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [eq]
  field_simp

#print axioms early_age
#print axioms early_factor
end WarmCore.Intake.Shadow
