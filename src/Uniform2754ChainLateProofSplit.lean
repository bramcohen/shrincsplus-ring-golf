import Uniform2754ChainLateProofCell
import Uniform2754ChainRepairPhysicalPartition
import Uniform2754ChainLateProofDefs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem splitCell (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    cell j k i = direct j k i + projected j k i + incomplete j k i := by
  have h : direct j k i + projected j k i =
      scale k i * ∑ m,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k (i.val+1) j.val m := by
    rw [direct,projected,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases o : ordered j m <;> simp [o,part]
  rw [cell,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.partition,h,incomplete,scale]
  split <;> ring

theorem last (j : Fin 44) (k : Fin 3) (i : Fin 28) (h : 40 ≤ j.val) :
    cell j k i = direct j k i := by
  rw [splitCell]
  simp [incomplete,projected,ordered,h,show ¬j.val < 34 by omega]

#print axioms splitCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
