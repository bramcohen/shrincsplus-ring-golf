import Uniform2754ChainPrefixProofTrace3U32Direct
import Uniform2754ChainPrefixProofOpenZero
import Uniform2754ChainPrefixProofDetailedOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
namespace PooledRows

open Ordered.Census
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
theorem totalTrace3U32 (bits : ℕ) :
    (∑ p, charge 1 2 p) ≤ 6 := by
  refine (combinedCost bits 1 2 Trace3U32.cuts).trans ?_
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact Trace3U32.direct bits

theorem detailedTrace3U32 (bits : ℕ) :
    combinedCharge bits 1 2 Trace3U32.cuts + ∑ p ∈ activeDates, Ordered.Census.residual 1 2 p ≤
      detailedOffer 1 2 := by
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact (Trace3U32.direct bits).trans (by decide +kernel)
#print axioms totalTrace3U32
#print axioms detailedTrace3U32
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
