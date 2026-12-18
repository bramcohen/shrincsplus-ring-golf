import Uniform2754ChainRadiusProofJointSolo22
import Uniform2754ChainRadiusProofJointLaneCore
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

def clipped (t : ℕ) := if t ≤ 5 then t else if t ≤ 10 then 10 else 11
theorem clippedEq (t : ℕ) : min 11 (laneLimit 22 t) = clipped t := by
  unfold laneLimit blockLimit clipped
  split_ifs <;> omega

theorem floor2 : ∀ i : Fin 12, floorDue 22 (Ordinary2754.cap 22) 2 (clipped i.val) =
    _root_.RadiusMini.Extended.order 2 (clipped i.val) := by decide +kernel

theorem single2 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({2} : Mask) (decide (12<n)) n B =
      _root_.RadiusMini.Extended.single 2 (clipped t) B n := by
  let big := decide (12<n)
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
#print axioms single2

theorem floor3 : ∀ i : Fin 12, floorDue 22 (Ordinary2754.cap 22) 3 (clipped i.val) =
    _root_.RadiusMini.Extended.order 3 (clipped i.val) := by decide +kernel

theorem single3 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({3} : Mask) (decide (12<n)) n B =
      _root_.RadiusMini.Extended.single 3 (clipped t) B n := by
  let big := decide (12<n)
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
#print axioms single3
end Long
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
