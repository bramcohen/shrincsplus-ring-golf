import Uniform2752LocalFourHM1Caps
import Uniform2752LateDirectPort
import Uniform2754ChainLateProofDpIncompleteClosed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
theorem lateBatched2752 : Edge.late * 10^6 ≤ batchedTargets.late :=
  Late.Rows.weightedLate lateDirect2752 Late.Rows.weightedIncompleteClosed

theorem lateSum2752 : lateSum ≤ 1144 := by
  have cap : batchedTargets.late ≤ 1144 := by
    change (1199570944 : ℚ) / 2^20 ≤ 1144
    exact batched_late_le_cap
  exact lateBatched2752.trans cap

#print axioms lateBatched2752
#print axioms lateSum2752
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
