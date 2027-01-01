import Uniform2754ChainLateProofDpSharedRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

theorem weightedLateTicksAt {D I : ℚ} (d : pooled direct ≤ D) (inc : pooled incomplete ≤ I)
    (room : D + 89609654 + I ≤ (1199570944 : ℚ)) :
    Edge.late * 10^6 ≤ (1199570944 : ℚ) / 2^20 :=
  pooledFitTicks D 89609654 I d weightedProjection inc room

theorem weightedLateTicks (d : pooled direct ≤ 723609753) (inc : pooled incomplete ≤ 384789314) :
    Edge.late * 10^6 ≤ (1199570944 : ℚ) / 2^20 :=
  weightedLateTicksAt d inc (by norm_num)

#print axioms weightedLateTicks
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
