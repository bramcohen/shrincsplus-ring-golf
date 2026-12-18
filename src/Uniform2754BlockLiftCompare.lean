import Uniform2754BlockLiftTable

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Uniform2754.Block (Rank)
open Polynomial (C)
set_option exponentiation.threshold 3000
set_option linter.unusedSectionVars false

variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)

def missed (x : Fin k → Middle) (y : T) : WordMask :=
    univ.filter fun i => ¬exactAt (runs middleEnd x (new y)) (ranks middleTags x (newTag y))
      (vec 2 (aim y)) i
def granted (x : Fin k → Middle) (y : T) :=
    unearned middleEnd middleTags x (new y) (newTag y) (vec 2 (aim y))

theorem granted_subset (x : Fin k → Middle) (y : T) :
    granted k aim new newTag x y ⊆ missed k aim new newTag x y := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 (Or.inl e)⟩

theorem below_equal (x : Fin k → Middle) (y : T) (h : ∀ j, activation (new y j))
    (lt : k+Fintype.card J < 8) :
    granted k aim new newTag x y = missed k aim new newTag x y := by
  apply Subset.antisymm (granted_subset ..)
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro (a | b)
  · exact (mem_filter.mp hi).2 a
  · obtain ⟨p,q⟩ := counts middleEnd x (new y) h i
    rw [p,q] at b
    have le := card_le_univ (following (atFirst middleEnd i) x)
    rw [Fintype.card_fin] at le
    omega

variable (fee : T → ℚ) (s : ℕ) (M : WordMask)
def originalEntry :=
  ∑ y ∈ t, ∑ x : Fin k → Middle, fee y *
    ind (survivors (runs middleEnd x (new y)) = s) * ind (missed k aim new newTag x y = M)
theorem below_exact (h : ∀ y ∈ t, ∀ j, activation (new y j)) (lt : k+Fintype.card J < 8) :
    entry k t aim new newTag fee s M = originalEntry k t aim new newTag fee s M := by
  rw [table_exact _ _ _ _ _ _ _ _ h,originalEntry]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x _
  rw [←below_equal k aim new newTag x y (h y hy) lt]
  rfl

theorem direct_ge (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y) :
    originalEntry k t aim new newTag fee s ∅ ≤ entry k t aim new newTag fee s ∅ := by
  rw [table_exact _ _ _ _ _ _ _ _ h,originalEntry]
  apply sum_le_sum
  intro y hy
  apply sum_le_sum
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> simp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn y hy) (pos _))
  by_cases e : missed k aim new newTag x y = ∅
  · have a := granted_subset k aim new newTag x y
    rw [e,subset_empty] at a
    unfold granted at a
    rw [e,a]
  rw [show ind (missed k aim new newTag x y = ∅) = 0 by simp [ind,e]]
  exact pos _
#print axioms direct_ge
#print axioms below_exact

end
end Alias29.U2754.BlockLift

