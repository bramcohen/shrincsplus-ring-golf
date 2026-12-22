import Uniform2754HighSourcePay
import Uniform2754OrderedEarlyPins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start.Pooled


def boundaries : Finset ℕ := {12,16,20,24,28}

def excess (k : Fin 3) (n : ℕ) :=
  commonPrice k n * (Load.unitCap k * ∑ d ∈ boundaries, dateRate k n d)

theorem overflowCharge (k : Fin 3) (n : ℕ) (s : CellSet) (h : Terminal12 k n) :
    (∑ z ∈ s, commonPrice k n * clipCost k n z.1 z.2 boundaries) ≤ excess k n := by
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left (physical_bound k n s boundaries ?_ h) ?_
  · intro d hd
    simp only [boundaries,mem_insert,mem_singleton] at hd
    omega
  unfold commonPrice Load.common
  positivity

#print axioms overflowCharge
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
