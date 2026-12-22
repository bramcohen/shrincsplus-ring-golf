import Uniform2754ChainLateProofDpDirectLow
import Uniform2754ChainLateProofDpWeightedClose
import Uniform2754ChainLateProofSatHighLoads
import Uniform2754LateIncompleteSeries
import Uniform2754LateProductRateCertified
import Uniform2754LateProductRateIdentity
import Uniform2754LateProductRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open _root_.Uniform2754.LateProduct
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

/-- The direct census and the incomplete series use the same checked rate matrices. -/
private theorem lateMatrices : Fast.FixedMatrices :=
  Fast.Box.certified Fast.Box.colZ0 Fast.Box.allChecked

theorem weightedDirectClosed : pooled direct ≤ 723609753 :=
  weightedDirect_of_high (Complete.highLoads lateMatrices)

theorem weightedIncompleteClosed : pooled incomplete ≤ 384789314 :=
  weightedIncomplete_of_series fun _ _ _ hu lo hi hc =>
    SeriesChecks.ofRows (A := Fast.words) (Fast.words_of_matrices lateMatrices)
      (Fast.allRows lo hi hu hc)

/-- The three pooled charges use 1,198,008,721 of the 1,199,570,944 late ticks. -/
theorem weightedLateClosed : Edge.late * 10^6 ≤ batchedTargets.late :=
  weightedLate weightedDirectClosed weightedIncompleteClosed

#print axioms weightedDirectClosed
#print axioms weightedIncompleteClosed
#print axioms weightedLateClosed
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
