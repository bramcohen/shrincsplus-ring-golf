import Uniform2754ChainRadiusProofJointReceipt22
import Uniform2754ChainRadiusProofJointMonotoneCore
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
open Polynomial _root_.Uniform2754.Small.Packed

theorem receipt22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22) {l : Mask} (hl : l ∈ Bands.first 0)
    (M : Table 22 0 l 8 0 8 0)
    (pay : ∀ i ∈ range 233, coldWeights 8 0 (hotGroups freq22) (quietGroups freq22)
      (readyTable 22 16 0 l 8 8 0) i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22.weight i : ℚ)) :
    histTotal 22 16 0 l freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have eb : mass freq22 (fun _ => 1) = 8 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have ea : mass freq22 (fun c => c.2.2.2) = 0 := by
    have ht : tierSize freq22 1 = 0 := by rw [(sizes freq22).2.1]; decide +kernel
    rw [←ht,tierSize]
    simp [mass,ten,tier]
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 l 8 0 8 0 eb ea (by decide) M]
  apply scope22
  intro i hi
  exact (mul_le_mul_of_nonneg_right
    (readyUpper (by decide) (by decide) hl 16 8 8 0 (by decide) _ small M i)
    (Nat.cast_nonneg _)).trans (pay i hi)

#print axioms receipt22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
