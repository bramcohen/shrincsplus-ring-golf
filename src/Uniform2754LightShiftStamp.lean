import Uniform2754ChainWarmProofTraceLagHornerMenuStack
import Uniform2754ChainRadiusProofJointShiftLightDueWords

/-! UNTESTED. A positive shift changes the early demand and the
two stamp offsets. The compiled stamp schedule itself is unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

def shiftedStart (μ L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  stackPrices q L B (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ * 2^(i.val+1))
    (fun i => 4+i.val) (earlyOp q big) (earlyOffer q big) (earlySlots m d [0,1,2,3])

theorem shiftedStart_eq (μ L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) (n : ℕ) :
    DueWords.frontLayer μ L q d m big n B = shiftedStart μ L B q d m big n := by
  have hv : earlyPass L q big = (fun A => transfer L (earlyOffer q big A)) :=
    funext (earlyTransfer L q big)
  rw [DueWords.frontLayer, hv]
  unfold shiftedStart
  rw [← stackEq]
  · rfl
  decide +kernel

def shiftedPrice (μ L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  let start := shiftedStart μ L B q d m big
  let h := k * (2^(d.val+1)-2) + μ * 2^(d.val+1)
  let front := Ordinary2754.Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - h
  let far := 256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-h
  stampValue L B q d big false start n front + precision *
    (if n=0 then 0 else fee L B (advanceCost q big (anchor d) (n-1)) *
      stampValue L B q d big true start (n-1) far)

theorem shiftedPrice_eq (μ L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool)
    (n : ℕ) (hn : n ≤ 28) :
    DueWords.front μ L q d k m big n B = shiftedPrice μ L B q d k m big n := by
  have hw := shiftedStart_eq μ L B q d m big
  simp only [DueWords.front, Pi.add_apply, DueWords.first, Bool.false_eq_true,
    if_false, if_true, times, shiftedPrice]
  have eq : (program q d).depth = 521 := rfl
  rw [eq, stampEq L B q d big false _ _ hw _ _ hn]
  cases n with
  | zero => rw [transfer, if_pos rfl]
  | succ n =>
    rw [transfer, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      stampEq L B q d big true _ _ hw _ n (by omega)]
    rfl

#print axioms shiftedPrice_eq
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
