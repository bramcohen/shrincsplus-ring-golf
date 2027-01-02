import Uniform2754BlockLiftPositive
import Uniform2754RimArithmeticDefPack
namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
section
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

variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))


open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Short2755.Primary.RootGame.Alias29.Contacts.Masks (ind)
open Polynomial (C)
variable (wt : X → ℚ) (cost : ℚ) (n : ℕ)

def computed (k : ℕ) : Polynomial ℚ :=
  let z := (Polynomial.X : Polynomial ℚ)
  let w := fun v => C (wt v)
  if ne : A.Nonempty then
    let r := A.min' ne
    kept 8 k (Fintype.card J) (early depart w r)
      (mass (atFirst depart r) (one depart tag target A z w) true)
      (rest arrive aux target A z (C cost))
  else
    (∑ v, w v * z ^ ((Run.initial (depart v)).atom 2).stay) ^ k *
      (C cost * z ^ survivors arrive)

theorem computed_ok (I : Type) [Fintype I] [DecidableEq I] (h : ∀ j, activation (arrive j)) :
    computed depart tag arrive aux target A wt cost (Fintype.card I) =
    ∑ x : I → X, polyRow depart tag x arrive aux target A wt cost := by
  unfold computed polyRow
  split
  · rename_i ne
    exact (run_lift _ _ _ _ _ _ _ _ _ I h ne).symm
  · rename_i neg
    rw [not_nonempty_iff_eq_empty.mp neg]
    exact (unconditioned _ _ _ _ _ _ _ _ I).symm

theorem lifted_mask (I : Type) [Fintype I] [DecidableEq I] (h : ∀ j, activation (arrive j))
    (M : WordMask) :
    difference (fun B => (computed depart tag arrive aux target B wt cost (Fintype.card I)).coeff n) M =
      ∑ x : I → X, survivorsAt depart x arrive wt cost n * ind (unearned depart tag x arrive aux target = M) := by
  simp_rw [computed_ok depart tag arrive aux target _ wt cost I h]
  exact exact_mask .. 
#print axioms lifted_mask

end
end Alias29.U2754.BlockLift
