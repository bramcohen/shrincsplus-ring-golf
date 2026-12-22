import Uniform2754LateIncompleteCell
import Uniform2754LateIncompleteCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts

theorem mappedDay (h : RootBound) (c : Fin 2) :
    DayPrice ⟨32+c.val,by omega⟩ (openCap (32+c.val)) := by
  refine ⟨?_,amount c.val,amountPaid h c.isLt,?_⟩
  · unfold openCap
    split <;> positivity
  intro d hd
  exact mappedCap c ⟨d,by omega⟩

theorem weightedIncomplete_of_root (h : RootBound) :
    pooled incomplete ≤ (384789314 : ℚ) := by
  exact incomplete_of_days (mappedDay h 0) (mappedDay h 1) (by decide +kernel)

#print axioms weightedIncomplete_of_root
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
