import Uniform2754ChainRadiusProofJointWide22
import Uniform2754ChainRadiusProofJointAllCold22
import Uniform2754ChainRadiusProofJointDone22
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
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 320000
variable {w : Window} {E L : ℕ} {freq : Code → ℕ}

theorem profile22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤
      (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) :=
  coldWide22 ok eb ea pilotMask22 (tableDefault 22 0 {0} 8 0 8 0)
    compressedRank22 Narrow.Carry.pilotRank (fromPayments payments22)

theorem aggregate22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤
      (_root_.RadiusMini.R22Grid.top (tierSize freq 2) (tierSize freq 3) : ℚ) / ((2^320 : ℕ):ℚ) :=
  (profile22 ok eb ea).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (boundedRead22 ok eb ea)) (by positivity))

theorem allFour22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (hy : w.y ≤ 4) (hz : w.z ≤ 4) :
    histTotal 22 16 0 {0} freq 8 0 ≤ (37053927622438089 : ℚ) / 10^25 := by
  refine (aggregate22 ok eb ea).trans ?_
  have h : tierSize freq 2 ≤ 4 ∧ tierSize freq 3 ≤ 4 :=
    ⟨ok.warm.trans hy,(show tierSize freq 3 ≤ w.z from ok.cold).trans hz⟩
  rw [_root_.RadiusMini.R22Grid.top,if_pos h]
  norm_num [_root_.RadiusMini.R22Grid.narrow]

theorem universal22 (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0) :
    histTotal 22 16 0 {0} freq 8 0 ≤ (37876278258560773 : ℚ) / 10^25 := by
  refine (aggregate22 ok eb ea).trans ?_
  unfold _root_.RadiusMini.R22Grid.top
  split <;> norm_num [_root_.RadiusMini.R22Grid.narrow,_root_.RadiusMini.R22Grid.wide]
#print axioms allFour22
#print axioms universal22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
