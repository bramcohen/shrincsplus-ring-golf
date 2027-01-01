import Uniform2754ChainRimAxis
import Uniform2754OrdinaryHistoryProbePickBandsFinalMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! SourceLean2752.md, lineSum with free chosen and late flags. -/
variable {H : Type} [Fintype H] [DecidableEq H]
variable (g : H → Status) (S D : H → Prop)

def keep (r : H → Run) := Masks.ind (∀ j, gate (g j) (S j) (D j) (r j))

def applyFlags (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ) (F : ℕ → ℚ) :=
  avg fun a => ∑ x : Masks.Mask, orientation m x *
    evaluateLine F (∏ j, line (g j) u b.val
      (lineWeight (g j) (S j) (D j) n b a x))

theorem flags_sum (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ) (F : ℕ → ℚ) :
    applyFlags g S D u b m n F =
      ∑ r ∈ Wide.available u b.val g,
        keep g S D r * tariff g r n * History2754.coeff b (Choice.plain ∘ r) m *
          F (live (moved b.val g r)).card := by
  unfold applyFlags
  simp_rw [← evaluateProduct, mul_sum]
  conv_lhs =>
    arg 1
    ext a
    rw [sum_comm]
  have dist {A B : Type} [Fintype A] (s : Finset B) (f : A → B → ℚ) :
      avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
    unfold avg
    rw [sum_comm, sum_div]
  rw [dist]
  refine sum_congr rfl fun r _ => ?_
  rw [History2754.coeff, ← avgTimes, ← avgRight]
  apply congrArg avg
  funext a
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [keep, Masks.allProduct, tariff, lineWeight, prod_mul_distrib, tested,
    Function.comp_apply, Choice.run]
  ring

theorem keep_le (r : H → Run) :
    keep g S D r ≤ keep g S (fun _ => False) r := by
  have h : (∀ j, gate (g j) (S j) (D j) (r j)) →
      (∀ j, gate (g j) (S j) False (r j)) :=
    fun h j => ⟨(h j).1, fun _ e => e.elim⟩
  by_cases e : ∀ j, gate (g j) (S j) (D j) (r j)
  · simp [keep, Masks.ind, e, h e]
  · simp only [keep, Masks.ind, if_neg e]
    split <;> norm_num

theorem tariff_nonneg (r : H → Run) (n : ℚ) (hn : 0 ≤ n) : 0 ≤ tariff g r n :=
  prod_nonneg fun _ _ => by unfold unitFee; split_ifs <;> positivity

theorem tariff_le (r : H → Run) : tariff g r 0 ≤ tariff g r 2 := by
  apply prod_le_prod
  · intro i _
    unfold unitFee
    split_ifs <;> positivity
  · intro i _
    apply mul_le_mul_of_nonneg_left
    · split <;> norm_num
    · unfold unitFee
      split_ifs <;> positivity

#print axioms flags_sum
#print axioms keep_le
#print axioms tariff_nonneg
#print axioms tariff_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
