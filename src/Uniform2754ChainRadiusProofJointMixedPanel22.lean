import Uniform2754ChainRadiusProofJointMixedFuse22
import Uniform2754ChainRadiusProofJointMixedBatch22x0
import Uniform2754ChainRadiusProofJointMixedBatch22x1
import Uniform2754ChainRadiusProofJointMixedBatch22x2
import Uniform2754ChainRadiusProofJointMixedBatch22x3
import Uniform2754ChainRadiusProofJointMixedBatch22x4
import Uniform2754ChainRadiusProofJointMixedBatch22x5
import Uniform2754ChainRadiusProofJointMixedBatch22x6
import Uniform2754ChainRadiusProofJointMixedBatch22x7
import Uniform2754ChainRadiusProofJointMixedBatch22x8
import Uniform2754ChainRadiusProofJointMixedBatch22x9
import Uniform2754ChainRadiusProofJointMixedBatch22x10
import Uniform2754ChainRadiusProofJointMixedBatch22x11
import Uniform2754ChainRadiusProofJointMixedBatch22x12
import Uniform2754ChainRadiusProofJointMixedBatch22x13
import Uniform2754ChainRadiusProofJointMixedBatch22x14
import Uniform2754ChainRadiusProofJointMixedFlow22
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
open _root_.RadiusMini.Mixed
set_option maxRecDepth 44000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1500000

def mixedFees : MixedGrid
  | 0, p, D, y, γ => (panel0 p D)[y*(9-p-D)+γ]!
  | 1, p, D, y, γ => (panel1 p D)[y*(9-p-D)+γ]!
  | 2, p, D, y, γ => (panel2 p D)[y*(9-p-D)+γ]!
  | 3, p, D, y, γ => (panel3 p D)[y*(9-p-D)+γ]!
  | 4, p, D, y, γ => (panel4 p D)[y*(9-p-D)+γ]!
  | 5, p, D, y, γ => (panel5 p D)[y*(9-p-D)+γ]!
  | 6, p, D, y, γ => (panel6 p D)[y*(9-p-D)+γ]!
  | 7, p, D, y, γ => (panel7 p D)[y*(9-p-D)+γ]!
  | 8, p, D, y, γ => (panel8 p D)[y*(9-p-D)+γ]!
  | 9, p, D, y, γ => (panel9 p D)[y*(9-p-D)+γ]!
  | 10, p, D, y, γ => (panel10 p D)[y*(9-p-D)+γ]!
  | 11, p, D, y, γ => (panel11 p D)[y*(9-p-D)+γ]!
  | 12, p, D, y, γ => (panel12 p D)[y*(9-p-D)+γ]!
  | 13, p, D, y, γ => (panel13 p D)[y*(9-p-D)+γ]!
  | 14, p, D, y, γ => (panel14 p D)[y*(9-p-D)+γ]!
  | _, _, _, _, _ => 0

theorem verifiedPrices : WeightedPrices mixedFees := by
  intro s hs p hp D hlo hd y hy γ hγ
  refine Long.fusedToValid s p D y γ _ hs (by omega) ?_
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 := by omega
  · exact panel0_ok p hp D hlo hd y hy γ hγ
  · exact panel1_ok p hp D hlo hd y hy γ hγ
  · exact panel2_ok p hp D hlo hd y hy γ hγ
  · exact panel3_ok p hp D hlo hd y hy γ hγ
  · exact panel4_ok p hp D hlo hd y hy γ hγ
  · exact panel5_ok p hp D hlo hd y hy γ hγ
  · exact panel6_ok p hp D hlo hd y hy γ hγ
  · exact panel7_ok p hp D hlo hd y hy γ hγ
  · exact panel8_ok p hp D hlo hd y hy γ hγ
  · exact panel9_ok p hp D hlo hd y hy γ hγ
  · exact panel10_ok p hp D hlo hd y hy γ hγ
  · exact panel11_ok p hp D hlo hd y hy γ hγ
  · exact panel12_ok p hp D hlo hd y hy γ hγ
  · exact panel13_ok p hp D hlo hd y hy γ hγ
  · exact panel14_ok p hp D hlo hd y hy γ hγ

theorem settledProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8) :
    ValidCell 22 16 0 false false (E+L) freq (blendedQuote mixedFees freq) :=
  weightedProfile ok eb verifiedPrices

#print axioms settledProfile
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
