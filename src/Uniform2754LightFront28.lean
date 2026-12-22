import Uniform2754LightStackRows
import Uniform2754LightShiftStamp

/-! UNTESTED. A zero shift recovers the ordinary front, including
its demand vector. All front slots use the same scalar evaluator. -/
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

def start28 (μ L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  stack28 q L B (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ * 2^(i.val+1))
    (fun i => 4+i.val) (earlyOp q big) (earlyOffer q big) (earlySlots m d [0,1,2,3])

theorem start28_eq (μ L B q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :
    shiftedStart μ L B q d m big = start28 μ L B q d m big := by
  funext n
  unfold start28
  rw [← stack28_eq _ _ _ _ _ _ _ _ _ _ early_enough, ← shiftedStart_eq]
  have hv : earlyPass L q big = (fun A => transfer L (earlyOffer q big A)) :=
    funext (earlyTransfer L q big)
  rw [ShiftWords.frontLayer, hv]
  all_goals rfl

def front28 (μ L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  let start := start28 μ L B q d m big
  let h := k * (2^(d.val+1)-2) + μ * 2^(d.val+1)
  let front := Ordinary2754.Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - h
  let far := 256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-h
  stampValue L B q d big false start n front + precision *
    (if n=0 then 0 else fee L B (advanceCost q big (anchor d) (n-1)) *
      stampValue L B q d big true start (n-1) far)

theorem front28_shift (μ L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool)
    (n : ℕ) (hn : n ≤ 28) :
    ShiftWords.front μ L q d k m big n B = front28 μ L B q d k m big n := by
  rw [shiftedPrice_eq _ _ _ _ _ _ _ _ _ hn]
  simp only [shiftedPrice, start28_eq, front28]

theorem front28_plain (L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool)
    (n : ℕ) (hn : n ≤ 28) :
    BatchMenu.front L q d k m big n B = front28 0 L B q d k m big n := by
  rw [← front28_shift _ _ _ _ _ _ _ _ _ hn]
  simp only [ShiftWords.front, ShiftWords.first, ShiftWords.frontLayer, BatchMenu.front,
    BatchMenu.first, frontLayer, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]

#print axioms front28_plain
#print axioms front28_shift
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
