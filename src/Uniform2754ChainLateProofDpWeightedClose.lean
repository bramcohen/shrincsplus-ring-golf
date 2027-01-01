import Uniform2754ChainLateProofDpPooled
import Uniform2754ChainLateProofDpSharedRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

/-- The generated projection theorem discharges the census term. Only the
direct rows and the two unfinished dates are needed from the other proofs. -/
theorem weightedLateAt {D I : ℚ} (d : pooled direct ≤ D) (inc : pooled incomplete ≤ I)
    (room : D + 89609654 + I ≤ batchedLateTicks) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  pooledFitAt D 89609654 I d weightedProjection inc room

theorem weightedLate (d : pooled direct ≤ 723609753) (inc : pooled incomplete ≤ 384789314) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  weightedLateAt d inc (by decide +kernel)

#print axioms weightedLate
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
