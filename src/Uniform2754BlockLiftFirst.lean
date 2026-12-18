import Uniform2754BlockLiftTest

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

variable (z : R) (w : X → R) (u : R)

def early (i : Fin 4) := ∑ v, if depart v < i.val then w v else 0
theorem silent_early (v : X) (ne : A.Nonempty) (lt : depart v < (A.min' ne).val) :
    silent (.initial (depart v)) (tag v) target A ∧
    ((Run.initial (depart v)).atom 2).stay = 0 := by
  constructor
  · intro i e
    have s : (A.min' ne).val ≤ i.val := A.min'_le _ e
    simp [Run.atSlot,show ¬ i.val < depart v by omega,show i.val ≠ depart v by omega,
      pays,automatic,compares]
  · have hi := (A.min' ne).isLt
    simp [Run.atom,Run.streak,show depart v ≠ 4 by omega]
theorem early_mass (ne : A.Nonempty) :
    mass (atFirst depart (A.min' ne)) (one depart tag target A z w) false =
      early depart w (A.min' ne) := by
  unfold mass early
  apply sum_congr rfl
  intro v _
  by_cases e : depart v < (A.min' ne).val
  · obtain ⟨a,b⟩ := silent_early depart tag target A v ne e
    simp [atFirst,not_le.mpr e,one,e,a,b]
  simp [atFirst,le_of_not_gt e,e]
theorem run_lift (I : Type) [Fintype I] [DecidableEq I]
    (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    (∑ x : I → X, testRow depart tag x arrive aux target A z w u) =
      kept 8 (Fintype.card I) (Fintype.card J) (early depart w (A.min' ne))
        (mass (atFirst depart (A.min' ne)) (one depart tag target A z w) true)
        (rest arrive aux target A z u) := by
  simp_rw [row_as_product depart tag _ arrive aux target A z w u h ne]
  rw [←sum_mul,finite_lift,early_mass _ _ _ _ _ _ ne]
#print axioms run_lift

theorem unconditioned (I : Type) [Fintype I] [DecidableEq I] :
    (∑ x : I → X, testRow depart tag x arrive aux target ∅ z w u) =
      (∑ v, w v * z ^ ((Run.initial (depart v)).atom 2).stay) ^ Fintype.card I *
      (u * z ^ survivors arrive) := by
  let f := fun (_ : I) (v : X) => w v * z ^ ((Run.initial (depart v)).atom 2).stay
  have p : (∏ i : I, ∑ v, f i v) =
      (∑ v, w v * z ^ ((Run.initial (depart v)).atom 2).stay) ^ Fintype.card I := by
    simp [f]
  rw [←p,Fintype.prod_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [testRow,if_pos (BlockCut.empty (runs depart x arrive) (ranks tag x aux) target),survivors_sum,pow_add]
  simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [mul_mul_mul_comm]
#print axioms unconditioned

end
end Alias29.U2754.BlockLift

