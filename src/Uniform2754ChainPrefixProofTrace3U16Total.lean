import Uniform2754ChainPrefixProofTrace3U16Direct
import Uniform2754ChainPrefixProofOpenZero
import Uniform2754ChainPrefixProofDetailedOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
namespace PooledRows

open Ordered.Census
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
theorem totalTrace3U16 (bits : ℕ) :
    (∑ p, charge 0 2 p) ≤ 78 := by
  refine (combinedCost bits 0 2 Trace3U16.cuts).trans ?_
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact Trace3U16.direct bits

theorem detailedTrace3U16 (bits : ℕ) :
    combinedCharge bits 0 2 Trace3U16.cuts + ∑ p ∈ activeDates, Ordered.Census.residual 0 2 p ≤
      detailedOffer 0 2 := by
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact (Trace3U16.direct bits).trans (by decide +kernel)
#print axioms totalTrace3U16
#print axioms detailedTrace3U16
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
