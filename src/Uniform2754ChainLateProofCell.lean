import Uniform2754OutsideTripleEdgePrice
import Uniform2754OutsideTripleMajorGate
import Uniform2754ChainLateProofDefs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def cell (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  Load.commonPrice k i * occurrenceCost (deepAt j.val) k (i.val+1) * 10^6 * 2^20

theorem small (j : Fin 44) (h : 32 ≤ j.val) (k : Fin 3) (i : Fin 28) (hi : i.val+1 < 3) :
    cell j k i = 0 := by
  have e : Major.threshold k.val j.val = 3 := by unfold Major.threshold; split <;> omega
  unfold cell
  rw [Major.zero (by omega : i.val+1 < Major.threshold k.val j.val)]
  simp

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
