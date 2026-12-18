import Uniform2754ChainWarmProofTracePilot
import Uniform2754ChainWarmProofTraceRates
import Uniform2754ChainWarmProofTraceLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

namespace Narrow
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open _root_.Uniform2754.ChainRimPack
namespace Carry

open WarmCore

theorem pilotRank (p : ℕ) (hp : p≤6) (i : Fin 16) (j : ℕ) (hj : j≤8+p) :
    finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤
      WarmCore.amount (Pilot.val p) (i.val*(8+p+1)+j) := by
  refine singleBound (k:=8) (by omega) (by omega) good16_8_1 ?_ hj
  rw [link16_8_1]
  exact Pilot.price p hp i

#print axioms pilotRank
