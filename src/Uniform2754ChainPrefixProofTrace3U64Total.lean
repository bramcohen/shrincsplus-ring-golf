import Uniform2754ChainPrefixProofTrace3U64Direct
import Uniform2754ChainPrefixProofOpenZero
import Uniform2754ChainPrefixProofDetailedOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
namespace PooledRows

open Ordered.Census
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
theorem totalTrace3U64 (bits : ℕ) :
    (∑ p, charge 2 2 p) ≤ 1 := by
  refine (combinedCost bits 2 2 Trace3U64.cuts).trans ?_
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact Trace3U64.direct bits

theorem detailedTrace3U64 (bits : ℕ) :
    combinedCharge bits 2 2 Trace3U64.cuts + ∑ p ∈ activeDates, Ordered.Census.residual 2 2 p ≤
      detailedOffer 2 2 := by
  rw [noResidual (i:=2) (by decide) (by decide),add_zero]
  exact (Trace3U64.direct bits).trans (by decide +kernel)
#print axioms totalTrace3U64
#print axioms detailedTrace3U64
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
