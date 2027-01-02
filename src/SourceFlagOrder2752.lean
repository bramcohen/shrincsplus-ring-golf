import SourceLateFlags2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired PhysicalRanks
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! SourceLean2752.md, Compare the same runs before and after removing the late flag. -/
variable {H : Type} [Fintype H] [DecidableEq H]
variable (g : H → Status) (S D : H → Prop) (u : ℕ) (b : Fin 11) (m : Mask)

theorem flags_le (n : ℚ) (hn : 0 ≤ n) (F : ℕ → ℚ) (hf : ∀ j, 0 ≤ F j) :
    applyFlags g S D u b m n F ≤ applyFlags g S (fun _ => False) u b m n F := by
  rw [flags_sum, flags_sum]
  refine sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (keep_le g S D r) (tariff_nonneg g r n hn))
    (coeffNN b m r)) (hf _)

theorem flags_gap (F : ℕ → ℚ) (hf : ∀ j, 0 ≤ F j) :
    applyFlags g S D u b m 2 F - applyFlags g S D u b m 0 F ≤
    applyFlags g S (fun _ => False) u b m 2 F -
    applyFlags g S (fun _ => False) u b m 0 F := by
  simp only [flags_sum, ← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sub_mul, ← sub_mul, ← mul_sub, ← sub_mul, ← sub_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (keep_le g S D r) (sub_nonneg.mpr (tariff_le g r)))
    (coeffNN b m r)) (hf _)

abbrev Blocks (k l t : ℕ) := Fin k ⊕ (Fin l ⊕ Fin t)

def status (k l t : ℕ) : Blocks k l t → Status
  | .inl _ => .centered
  | .inr _ => .pending

def chosen (k l t : ℕ) : Blocks k l t → Prop
  | .inl _ => False
  | .inr _ => True

def lastBlock (k l t : ℕ) : Blocks k l t → Prop
  | .inr (.inr _) => True
  | _ => False

theorem actual_flags (n : ℚ) (k l t : ℕ) (F : ℕ → ℚ) :
    applyFlags (status k l t) (chosen k l t) (lastBlock k l t) u b m n F =
      evalPowers u b m n k (l+t) t F := by
  unfold applyFlags evalPowers
  apply congrArg avg
  funext a
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [status, chosen, lastBlock, powers, row, mul_assoc]

theorem early_flags (n : ℚ) (k l t : ℕ) (F : ℕ → ℚ) :
    applyFlags (status k l t) (chosen k l t) (fun _ => False) u b m n F =
      evalPowers u b m n k (l+t) 0 F := by
  unfold applyFlags evalPowers
  apply congrArg avg
  funext a
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [status, chosen, powers, row, pow_add, mul_assoc]

#print axioms flags_le
#print axioms flags_gap
#print axioms actual_flags
#print axioms early_flags
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
