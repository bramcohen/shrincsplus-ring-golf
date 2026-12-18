import Uniform2754BlockLiftPolynomial
import Uniform2754BlockPilot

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

abbrev directionEnd := _root_.Uniform2754.Block.depart
theorem direction_count : ∀ i : Fin 4,
    (univ.filter (fun b : Fin 16 => directionEnd b < i.val)).card = 16 - (16 >>> i.val) := by
  decide +kernel

abbrev Middle := Fin 16 × Rank
def middleEnd (v : Middle) := directionEnd v.1
def middleTags (v : Middle) : Ranks := vec 2 v.2
def earlyCount (i : Fin 4) := (16 - (16 >>> i.val)) * 1445
theorem middleEarly {R : Type} [CommSemiring R] (i : Fin 4) :
    early middleEnd (fun _ => (1:R)) i = (earlyCount i : R) := by
  rw [early,Fintype.sum_prod_type]
  have eq (b : Fin 16) : (∑ z : Rank, if middleEnd (b,z) < i.val then (1:R) else 0) =
      if directionEnd b < i.val then (1445:R) else 0 := by
    by_cases h : directionEnd b < i.val <;> simp [middleEnd,h,Rank]
  simp_rw [eq]
  rw [←sum_filter,sum_const,direction_count,nsmul_eq_mul]
  simp [earlyCount]

theorem early_numbers : earlyCount 0 = 0 ∧ earlyCount 1 = 11560 ∧
    earlyCount 2 = 17340 ∧ earlyCount 3 = 20230 := by decide
#print axioms middleEarly

end
end Alias29.U2754.BlockLift

