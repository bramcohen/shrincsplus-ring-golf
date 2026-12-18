import Uniform2754BlockLiftPositive
import Uniform2754RimArithmeticDefPack

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical
set_option linter.unusedSectionVars false

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)
open Polynomial (C)
variable (wt : X → ℚ) (cost : ℚ) (n : ℕ)

def unearned : WordMask := univ.filter fun i =>
  ¬cutAt (runs depart x arrive) (ranks tag x aux) target i

theorem unearned_iff : A ⊆ unearned depart tag x arrive aux target ↔
    noHitCut (runs depart x arrive) (ranks tag x aux) target A := by
  simp [unearned,noHitCut,Finset.subset_iff]
def survivorsAt :=
  (∏ j, wt (x j)) * cost * ind (survivors (runs depart x arrive) = n)
def polyRow :=
  testRow depart tag x arrive aux target A (Polynomial.X : Polynomial ℚ)
    (fun v => C (wt v)) (C cost)
theorem row_coeff :
    (polyRow depart tag x arrive aux target A wt cost).coeff n =
    survivorsAt depart x arrive wt cost n * ind (A ⊆ unearned depart tag x arrive aux target) := by
  rw [unearned_iff]
  unfold polyRow testRow survivorsAt ind
  rw [←map_prod,←map_mul]
  by_cases e : noHitCut (runs depart x arrive) (ranks tag x aux) target A
  · simp only [if_pos e,mul_one,Polynomial.coeff_C_mul_X_pow]
    rw [show survivors (runs depart x arrive) = n ↔ n = survivors (runs depart x arrive) from eq_comm]
    split <;> simp
  · simp [e]
theorem exact_mask (I : Type) [Fintype I] [DecidableEq I] (M : WordMask) :
    difference (fun B => (∑ x : I → X, polyRow depart tag x arrive aux target B wt cost).coeff n) M =
    ∑ x : I → X, survivorsAt depart x arrive wt cost n *
      ind (unearned depart tag x arrive aux target = M) := by
  simp_rw [Polynomial.finsetSum_coeff,row_coeff]
  exact recoverMiss (fun x => unearned depart tag x arrive aux target) M
    (fun x => survivorsAt depart x arrive wt cost n)
#print axioms exact_mask

theorem mask_nonneg (I : Type) [Fintype I] [DecidableEq I] (M : WordMask)
    (hw : ∀ v, 0 ≤ wt v) (hu : 0 ≤ cost) :
    0 ≤ difference (fun B => (∑ x : I → X, polyRow depart tag x arrive aux target B wt cost).coeff n) M := by
  rw [exact_mask]
  apply sum_nonneg
  intro x _
  have nn (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> simp
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun j _ => hw _) hu) (nn _)) (nn _)
#print axioms mask_nonneg

end
end Alias29.U2754.BlockLift

