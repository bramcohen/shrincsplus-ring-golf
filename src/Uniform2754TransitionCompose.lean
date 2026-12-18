import Uniform2754TransitionWeighted
namespace Uniform2754.Transition
open Short2755.Primary.RootGame.Alias29.Reentry
open BlockCut BlockCut.Correction Finset
open _root_.Alias29.U2754.BlockLift
open _root_.Uniform2754.Block
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def singletonMass (W : Mask → ℚ) (i : Fin 4) :=
  ∑ M : Mask, if i ∈ M then W M else 0

-- An upper continuation can be substituted first. Recompute its increments for this step.
theorem propagate (W V actual upper : Mask → ℚ) (c cap : Fin 4 → ℚ)
    (positive : ∀ M, 0 ≤ W M) (step : ∀ M, actual M ≤ upper M)
    (base : ∑ M, W M * residual upper c M ≤ ∑ M, V M * residual upper c M)
    (nonneg : ∀ i, 0 ≤ c i)
    (budget : ∀ i, singletonMass W i - singletonMass V i ≤ cap i) :
    ∑ M, W M * actual M ≤ ∑ M, V M * upper M + ∑ i, c i * cap i := by
  have a : ∑ M, W M * actual M ≤ ∑ M, W M * upper M :=
    sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (step M) (positive M)
  have b : (∑ i, c i * singletonMass W i) - (∑ i, c i * singletonMass V i)
      ≤ ∑ i, c i * cap i := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (budget i) (nonneg i)
  rw [separate,separate] at base
  unfold singletonMass at b
  linarith

variable {J T : Type} [Fintype J] [DecidableEq J]
    (k : ℕ) (t : Finset T) (aim : T → Rank)
    (new : T → J → Run) (newTag : T → J → Ranks) (fee : T → ℚ) (s : ℕ)
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

theorem middleStep (actual upper : Mask → ℚ) (c cap : Fin 4 → ℚ)
    (step : ∀ M, actual M ≤ upper M) (hc : increment upper c) (nnc : ∀ i, 0 ≤ c i)
    (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y)
    (small : Fintype.card J < 8) (digits : ∀ y ∈ t, ∀ j, total (newTag y j) = 12)
    (budget : ∀ i, singletonMass (originalEntry k t aim new newTag fee s) i -
      singletonMass (entry k t aim new newTag fee s) i ≤ cap i) :
    ∑ M, originalEntry k t aim new newTag fee s M * actual M ≤
      ∑ M, entry k t aim new newTag fee s M * upper M + ∑ i, c i * cap i := by
  refine propagate _ _ _ _ _ _ ?_ step
    (middlePrice k t aim new newTag fee s upper c hc h nn small digits) nnc budget
  intro M
  apply sum_nonneg
  intro y hy
  apply sum_nonneg
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
  exact mul_nonneg (mul_nonneg (nn y hy) (pos _)) (pos _)

-- Removing this missed slot requires every original still present at i to continue at i.
theorem forced {H : Type} [Fintype H] (r : H → Run) (tag : H → Fin 4 → ℕ)
    (target : Fin 4 → ℕ) (i : Fin 4)
    (a : ¬exactAt r tag target i) (b : cutAt r tag target i) :
    8 ≤ (old r i).card + (fresh r).card ∧
      ∀ j ∈ old r i, (r j).atSlot i = .follow := by
  refine ⟨b.resolve_left a,?_⟩
  intro j hj
  have h := (mem_filter.mp hj).2
  have na : ¬automatic ((r j).atSlot i) := fun e => a ⟨j,Or.inl e⟩
  cases e : r j <;> simp [e,original,Run.atSlot,automatic] at h na ⊢
  split_ifs at * <;> simp_all <;> omega

#print axioms middleStep
#print axioms forced
end
end Uniform2754.Transition
