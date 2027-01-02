import Uniform2754ChainRadiusProofJointShiftForwardCore
import Uniform2754ChainRadiusProofJointShiftDeckValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open scoped Classical
noncomputable section

def measured (i : Fin 28) :=
  (∑ j, Load.commonPrice j i * forwardRate (2^500) (naturalDeck gridUnit) j i) * 10^6


theorem measuredBound : dutyPrice (naturalDeck gridUnit) ≤ ∑ i, measured i := by
  exact measuredForBound _ (fun _ _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms measuredBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
