import Uniform2754LightRecordCeiling

/-! UNTESTED. The 24 integer row units of a charge bill need not be supplied: the least unit of each row is
the ceiling division of its numerator by its denominator.  Under positive denominators every row test holds
automatically, and `checkedUnits` of the derived bill reduces to the single total budget. No `sorry`. -/
namespace Uniform2754.LightRecordCeiling
open Finset

theorem ceil_mul_ge (n d : ℕ) (hd : 0 < d) : n ≤ (n + d - 1) / d * d := by
  have e := Nat.div_add_mod (n + d - 1) d
  have lt := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm]
  generalize d * ((n + d - 1) / d) = t at e ⊢
  generalize (n + d - 1) % d = r at e lt
  omega

/-- The least unit of one charge row, by ceiling division. -/
def leastUnit (x w s : ℕ × ℕ) : ℕ :=
  (x.1*w.1*s.1*10^15 + x.2*w.2*s.2 - 1) / (x.2*w.2*s.2)

theorem rowOk_leastUnit (x w s : ℕ × ℕ) (hx : 0 < x.2) (hw : 0 < w.2) (hs : 0 < s.2) :
    rowOk x w s (leastUnit x w s) = true := by
  have hd : 0 < x.2*w.2*s.2 := Nat.mul_pos (Nat.mul_pos hx hw) hs
  have h2 : x.1*w.1*s.1*10^15 ≤ leastUnit x w s * (x.2*w.2*s.2) := ceil_mul_ge _ _ hd
  unfold rowOk
  exact decide_eq_true ⟨hd, h2⟩

theorem stagePair_den_pos (b : ℕ) : 0 < (stagePair b).2 := by
  unfold stagePair
  split <;> simp

/-- The bill whose units are the least ones. -/
def autoBill (x : ℕ → ℕ → ℕ × ℕ) (weight : ℕ → ℕ × ℕ) : ℕ → ℕ → (ℕ × ℕ) × ℕ :=
  fun b i => (x b i, leastUnit (x b i) (weight i) (stagePair b))

/-- `checkedUnits` of the least-unit bill needs only positive denominators and the total budget. -/
theorem checkedUnits_auto (x : ℕ → ℕ → ℕ × ℕ) (weight : ℕ → ℕ × ℕ) (ceiling : ℕ)
    (hx : ∀ b i, b < 8 → i < 3 → 0 < (x b i).2) (hw : ∀ i, i < 3 → 0 < (weight i).2)
    (budget : ((List.range 24).map fun j =>
      leastUnit (x (j/3) (j%3)) (weight (j%3)) (stagePair (j/3))).sum ≤ ceiling * 10^6) :
    checkedUnits (autoBill x weight) weight ceiling = true := by
  simp only [checkedUnits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨?_, budget⟩
  intro j hj
  exact rowOk_leastUnit _ _ _ (hx _ _ (by omega) (by omega)) (hw _ (by omega))
    (stagePair_den_pos _)

#print axioms ceil_mul_ge
#print axioms rowOk_leastUnit
#print axioms checkedUnits_auto
end Uniform2754.LightRecordCeiling
