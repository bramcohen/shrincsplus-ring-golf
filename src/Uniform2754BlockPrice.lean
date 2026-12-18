import Uniform2754BlockLiftCompare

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

def supersets (B : WordMask) : Finset WordMask := univ.filter fun D => B ⊆ D
theorem inhabitedAbove (B : WordMask) : (supersets B).Nonempty :=
  ⟨B,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩

def price (f : WordMask → ℚ) (B : WordMask) : ℚ :=
  (supersets B).sup' (inhabitedAbove B) f

theorem safe (f : WordMask → ℚ) {B D : WordMask} (h : B ⊆ D) :
    f D ≤ price f B := le_sup' f (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem cheapest (f : WordMask → ℚ) (B : WordMask) (p : ℚ)
    (h : ∀ D, B ⊆ D → f D ≤ p) : price f B ≤ p := by
  apply sup'_le
  intro D hd
  exact h D (mem_filter.mp hd).2

theorem unchanged (f : WordMask → ℚ) (a : Antitone f) (B : WordMask) :
    price f B = f B := le_antisymm (cheapest f B _ fun _ h => a h) (safe f Subset.rfl)

variable (fee : T → ℚ) (s : ℕ)

theorem boundPrice (h : ∀ y ∈ t, ∀ j, activation (new y j)) (nn : ∀ y ∈ t, 0 ≤ fee y)
    (f : WordMask → ℚ) :
    ∑ M : WordMask, originalEntry k t aim new newTag fee s M * f M ≤
      ∑ M : WordMask, entry k t aim new newTag fee s M * price f M := by
  simp_rw [originalEntry,table_exact _ _ _ _ _ _ _ _ h,sum_mul]
  rw [sum_comm,sum_comm (s := univ) (t := t)]
  apply sum_le_sum
  intro y hy
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Fin k → Middle))]
  apply sum_le_sum
  intro x _
  have pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
  have e := safe f (granted_subset k aim new newTag x y)
  have b := mul_le_mul_of_nonneg_left e (mul_nonneg (nn y hy)
    (pos (survivors (runs middleEnd x (new y)) = s)))
  simpa [ind,mul_ite,ite_mul,granted] using b

#print axioms boundPrice
end
end Alias29.U2754.BlockLift
