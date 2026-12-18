import Uniform2754BlockLiftFirst

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

variable (H k d : ℕ) (a b u : ℚ)
theorem weight_nn (c : ℕ) (ha : 0 ≤ a) : 0 ≤ weight k c a :=
  mul_nonneg (by exact_mod_cast Nat.zero_le _) (pow_nonneg ha _)
theorem lift_nn (row : ℕ → ℚ) (ha : 0 ≤ a) (hr : ∀ c, c ≤ k → c+d < H → 0 ≤ row c) :
    0 ≤ lift H k d a row := by
  apply sum_nonneg
  intro c m
  obtain ⟨le,lt⟩ := total_degree m
  exact mul_nonneg (weight_nn k a c ha) (hr c le lt)
theorem partial_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 ≤ kept H k d a b u ∧ 0 ≤ dropped H k d a b u ∧ kept H k d a b u ≤ (a+b)^k * u := by
  have tail : 0 ≤ dropped H k d a b u := by
    apply sum_nonneg
    exact fun c _ => mul_nonneg (weight_nn k a c ha) (mul_nonneg (pow_nonneg hb c) hu)
  exact ⟨lift_nn _ _ _ _ _ ha (fun c _ _ => mul_nonneg (pow_nonneg hb c) hu),tail,
    by rw [←split_mass H k d a b u];exact le_add_of_nonneg_right tail⟩

theorem offset_row (v : ℚ) (h : a ≤ v) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    0 ≤ kept H k d a (v-a) u ∧
    kept H k d a (v-a) u + dropped H k d a (v-a) u = v^k * u ∧
    kept H k d a (v-a) u ≤ v^k * u := by
  have e := partial_bound H k d a _ u ha (sub_nonneg.mpr h) hu
  simpa only [add_sub_cancel] using And.intro e.1
    (And.intro (split_mass H k d a (v-a) u) e.2.2)
#print axioms offset_row

end
end Alias29.U2754.BlockLift

