import Uniform2754ChainRadiusProofJointOwnerLift22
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
theorem flagTotal (W : FullGrid) {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible 22 0 w E L freq) (ed : LatePair.decode (22-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (k : ℕ) (l : Bool → ℕ) (v : Bool) :
    gridTotal W freq k l v ≤ gridTotal W (upperProfile 22 0 w E L (flags freq)) k l v :=
  sum_le_sum fun m _ => sum_le_sum fun s _ =>
    Nat.mul_le_mul_left _ (envelopeValue P ed W m s)

theorem flagPrice (W : FullGrid) (paid : DegreePaid W)
    {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      ownedPrice22 W (upperProfile 22 0 w (Paired.load p false) (Paired.load p true)
        (flags (pickFrequency 0 g p))) w.k (Paired.load p) := by
  have tr := flagTotal W (LatePair.possible h hp 0) (actualDecode h hp 0) w.k (Paired.load p)
  refine (gridPay22 W paid h hp).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add (tr true) (tr false))) (Nat.cast_nonneg _)
#print axioms flagPrice
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
