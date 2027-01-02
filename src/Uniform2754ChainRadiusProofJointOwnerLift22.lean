import Uniform2754ChainRadiusProofJointOwnerProfileCore
import Uniform2754ChainRadiusProofJointUpper
import Uniform2754ChainRadiusProofJointOwnerGridBill22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

theorem envelopeValue {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible 22 0 w E L freq) (ed : LatePair.decode (22-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (W : FullGrid) (m : Mask) (s : ℕ) :
    ownedCell W freq m s ≤ ownedCell W (upperProfile 22 0 w E L (flags freq)) m s := by
  obtain ⟨eb,ea⟩ := envelopeSizes P ed
  simp only [ownedCell,eb,ea]
  split
  · have hn : mass freq (fun _ => 1) ≤ 28 := by have := P.count;omega
    apply liftOwner _ _ _ _ _ hn (eb.le.trans hn) (liftPossible P ed)
    · exact (congrArg hotGroups ed).symm.trans rfl
    exact (congrArg quietGroups ed).symm.trans rfl
  exact le_rfl

#print axioms envelopeValue
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
