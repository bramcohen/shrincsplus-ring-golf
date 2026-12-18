import Uniform2754BlockLiftRun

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

def one (v : X) :=
  if silent (.initial (depart v)) (tag v) target A then
    w v * z ^ ((Run.initial (depart v)).atom 2).stay else 0
def rest :=
  if ∀ j, silent (arrive j) (aux j) target A then u * z ^ survivors arrive else 0
def testRow :=
  if noHitCut (runs depart x arrive) (ranks tag x aux) target A then
    (∏ j, w (x j)) * u * z ^ survivors (runs depart x arrive) else 0

theorem survivors_sum :
    survivors (runs depart x arrive) =
      (∑ j, ((Run.initial (depart (x j))).atom 2).stay) + survivors arrive := by
  rw [survivors,Fintype.sum_sum_type]
  rfl
theorem one_product :
    (∏ j, one depart tag target A z w (x j)) =
      if ∀ j, silent (.initial (depart (x j))) (tag (x j)) target A then
        (∏ j, w (x j)) * z ^ (∑ j, ((Run.initial (depart (x j))).atom 2).stay) else 0 := by
  split
  · rename_i e
    simp only [one,e,if_true,prod_mul_distrib,prod_pow_eq_pow_sum]
  · rename_i e
    push Not at e
    obtain ⟨j,h⟩ := e
    exact prod_eq_zero (mem_univ j) (by simp [one,h])
theorem row_as_product (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    testRow depart tag x arrive aux target A z w u =
      (if (following (atFirst depart (A.min' ne)) x).card + Fintype.card J < 8
        then ∏ j, one depart tag target A z w (x j) else 0) * rest arrive aux target A z u := by
  rw [testRow,one_product,rest,survivors_sum,pow_add]
  simp only [cut_split depart tag x arrive aux target A h ne]
  split_ifs <;> first | ac_rfl | simp_all
#print axioms row_as_product

end
end Alias29.U2754.BlockLift

