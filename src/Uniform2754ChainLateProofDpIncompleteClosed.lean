import Uniform2754LateIncompleteSeries
import Uniform2754LateProductRateCertified
import Uniform2754LateProductRateIdentity
import Uniform2754LateProductRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
set_option autoImplicit false
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open _root_.Uniform2754.LateProduct
open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

/-- The checked rate matrices of the late product. -/
private theorem lateMatrices : Fast.FixedMatrices :=
  Fast.Box.certified Fast.Box.colZ0 Fast.Box.allChecked

/-- The pooled charge of the incomplete late tickets is at most `384789314`, from the checked
rate matrices and the series of row checks. -/
theorem weightedIncompleteClosed : pooled incomplete ≤ 384789314 :=
  weightedIncomplete_of_series fun _ _ _ hu lo hi hc =>
    SeriesChecks.ofRows (A := Fast.words) (Fast.words_of_matrices lateMatrices)
      (Fast.allRows lo hi hu hc)

#print axioms weightedIncompleteClosed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
