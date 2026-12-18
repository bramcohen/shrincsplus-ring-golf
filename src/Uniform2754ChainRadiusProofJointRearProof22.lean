import Uniform2754ChainRadiusProofJointMaster22
import Uniform2754ChainRadiusProofJointLong22
import Uniform2754ChainRadiusProofJointSolo22Proof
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
namespace Long
open MenuDP MenuDP.BatchMenu Bands.Cohorts.ChainRim.Adjusted.Tight
open _root_.RadiusMini.Extended _root_.RadiusMini.Trial
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 7000000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem ofSide (t : ℕ) : clipped t ≤ 5 ∨ clipped t=10 ∨ clipped t=11 := by
  unfold clipped;split_ifs <;> omega

theorem soloRead2 (t e a j : ℕ) (he : e ≤ 22) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({2} : Mask) (decide (12<e)) e a j =
      limb (2^1440) ((side2 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := exactSide2 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({2} : Mask) (decide (12<e)) e 1 <
      BatchMenu.radix 22 := by
    rw [single2 _ _ _ he]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({2} : Mask) (decide (12<e)))
    _ e a j he (ha.trans he) (hj.trans he) small).symm
  rw [read,single2 _ _ _ he]
  change _root_.RadiusMini.Extended.single 2 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem soloRead3 (t e a j : ℕ) (he : e ≤ 22) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({3} : Mask) (decide (12<e)) e a j =
      limb (2^1440) ((side3 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := exactSide3 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({3} : Mask) (decide (12<e)) e 1 <
      BatchMenu.radix 22 := by
    rw [single3 _ _ _ he]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({3} : Mask) (decide (12<e)))
    _ e a j he (ha.trans he) (hj.trans he) small).symm
  rw [read,single3 _ _ _ he]
  change _root_.RadiusMini.Extended.single 3 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem actualRear (m : Fin 16) (p e a j : ℕ) (he : e ≤ 22) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p))
      (Bands.Cohorts.ChainRim.masked m) (decide (12<e)) e a j =
        _root_.RadiusMini.Extended.rear m p e a j := by
  unfold _root_.RadiusMini.Extended.rear
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 4 = ({2} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 4)
        from ⟨2,by decide,mv⟩),clippedEq,mv]
    exact soloRead2 _ _ _ _ he ha hj
  rename_i h4
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 8 = ({3} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 8)
        from ⟨3,by decide,mv⟩),clippedEq,mv]
    exact soloRead3 _ _ _ _ he ha hj
  rename_i h8
  split
  · rename_i small
    rw [Joint.ordinaryPrice22 h4 h8 _ _ _ _ _ small (ha.trans small) (hj.trans small),storedEq]
    rfl
  rename_i high
  rw [Long.ordinaryPrice22 h4 h8 _ _ _ _ _ (by simp;omega) he (ha.trans he) (hj.trans he),
    show decide (12<e) = true by simp;omega] 
  have eq := exactNormal m h4 h8 ⟨e-15,by omega⟩
  dsimp only at eq
  rw [show 15+(e-15)=e by omega] at eq
  rw [eq]
  rfl
#print axioms actualRear
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
