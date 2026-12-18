import Uniform2754ChainRadiusProofJointHighRear22
import Uniform2754ChainRadiusProofJointRearProof22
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
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Scalar MenuDP.BatchMenu.Scalar.Direct.Variable
open _root_.RadiusMini.Extended
set_option maxHeartbeats 12000000
set_option maxRecDepth 43000
set_option exponentiation.threshold 1500000

theorem highSingle2 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({2} : Mask) (true) n B =
      _root_.RadiusMini.Extended.highSingle 2 (clipped t) B n := by
  let big := true
  have h : Draws.ceiling (ceilingDepth 2) Card22x2.pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 2 (clipped t) =
      _root_.RadiusMini.Extended.order 2 (clipped t) := by
    have he : clipped (clipped t) = clipped t := by unfold clipped;split_ifs <;> omega
    have a := floor2 ⟨clipped t,by unfold clipped;split_ifs <;> omega⟩
    dsimp only at a
    rwa [he] at a
  have eq (A : Finset Wide.Ticket) :
      latePass 22 22 big A = BatchMenu.transfer 22 (Card22x2.payAt big false A) := by
    simp only [latePass,Card22x2.payAt,Bool.false_eq_true,if_false]
    split
    · rfl
    funext x i R;cases i <;> simp [BatchMenu.transfer]
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord (Card22x2.shape big) (fun i => latePass 22 22 big (Card22x2.offer i))
    BatchMenu.one 521 (Draws.ceiling (ceilingDepth 2) Card22x2.pile)
    (floorDue 22 (Ordinary2754.cap 22) 2 (clipped t)) n B = _
  simp only [h,k,eq,←tableEq]
  exact Card22x2.valid508 22 B big false 521 _ n (by omega)

theorem highSingle3 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({3} : Mask) (true) n B =
      _root_.RadiusMini.Extended.highSingle 3 (clipped t) B n := by
  let big := true
  have h : Draws.ceiling (ceilingDepth 3) Card22x3.pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 (clipped t) =
      _root_.RadiusMini.Extended.order 3 (clipped t) := by
    have he : clipped (clipped t) = clipped t := by unfold clipped;split_ifs <;> omega
    have a := floor3 ⟨clipped t,by unfold clipped;split_ifs <;> omega⟩
    dsimp only at a
    rwa [he] at a
  have eq (A : Finset Wide.Ticket) :
      latePass 22 22 big A = BatchMenu.transfer 22 (Card22x3.payAt big false A) := by
    simp only [latePass,Card22x3.payAt,Bool.false_eq_true,if_false]
    split
    · rfl
    funext x i R;cases i <;> simp [BatchMenu.transfer]
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord (Card22x3.shape big) (fun i => latePass 22 22 big (Card22x3.offer i))
    BatchMenu.one 521 (Draws.ceiling (ceilingDepth 3) Card22x3.pile)
    (floorDue 22 (Ordinary2754.cap 22) 3 (clipped t)) n B = _
  simp only [h,k,eq,←tableEq]
  exact Card22x3.valid508 22 B big false 521 _ n (by omega)

open Bands.Cohorts.ChainRim.Adjusted.Tight _root_.RadiusMini.Extended _root_.RadiusMini.Trial _root_.Uniform2754.Small.Packed
theorem largeRead2 (t e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({2} : Mask) (true) e a j =
      limb (2^1440) ((highSide2 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := highOK2 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({2} : Mask) (true) e 1 <
      BatchMenu.radix 22 := by
    rw [highSingle2 _ _ _ (by omega)]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({2} : Mask) (true))
    _ e a j (by omega) (by omega) (by omega) small).symm
  rw [read,highSingle2 _ _ _ (by omega)]
  change _root_.RadiusMini.Extended.highSingle 2 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem largeRead3 (t e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({3} : Mask) (true) e a j =
      limb (2^1440) ((highSide3 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := highOK3 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({3} : Mask) (true) e 1 <
      BatchMenu.radix 22 := by
    rw [highSingle3 _ _ _ (by omega)]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({3} : Mask) (true))
    _ e a j (by omega) (by omega) (by omega) small).symm
  rw [read,highSingle3 _ _ _ (by omega)]
  change _root_.RadiusMini.Extended.highSingle 3 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem extraRear (m : Fin 16) (p e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p))
      (Bands.Cohorts.ChainRim.masked m) (true) e a j =
        _root_.RadiusMini.Extended.additional m p e a j := by
  unfold _root_.RadiusMini.Extended.additional
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 4 = ({2} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 4)
        from ⟨2,by decide,mv⟩),clippedEq,mv]
    exact largeRead2 _ _ _ _ he ha hj
  rename_i h4
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 8 = ({3} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 8)
        from ⟨3,by decide,mv⟩),clippedEq,mv]
    exact largeRead3 _ _ _ _ he ha hj
  rename_i h8
  rw [Long.ordinaryPrice22 h4 h8 _ _ _ _ _ rfl (by omega) (by omega) (by omega)]
  have eq := highNormal m h4 h8 ⟨e,by omega⟩
  dsimp only at eq
  rw [eq]
  rfl
#print axioms extraRear
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
