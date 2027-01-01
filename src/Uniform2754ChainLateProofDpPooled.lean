import Uniform2754ChainLateProofDpPooledCore
import Uniform2754ChainPrefixProofAggregate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem pooledFitAt (D P I : ℚ) (d : pooled direct ≤ D) (p : pooled projected ≤ P)
    (inc : pooled incomplete ≤ I) (room : D + P + I ≤ batchedLateTicks) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  change Edge.late * 10^6 ≤ (batchedLateTicks:ℚ) / 2^20
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20), pooled_split]
  exact (add_le_add (add_le_add d p) inc).trans room

theorem pooledFit (D P I : ℚ) (d : pooled direct ≤ D) (p : pooled projected ≤ P)
    (inc : pooled incomplete ≤ I) (room : D + P + I ≤ 870209284) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  pooledFitAt D P I d p inc (room.trans batchedLegacy)

#print axioms pooledFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
