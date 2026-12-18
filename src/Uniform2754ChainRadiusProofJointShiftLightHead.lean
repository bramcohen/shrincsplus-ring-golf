import Uniform2754ChainRadiusProofJointShiftLightDepth
import Uniform2754ChainRadiusProofJointShiftLightTrial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


def headCheck (q : ℕ) (d : Fin 4) (count extra : ℕ) (big far : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2) + extra*2^(d.val+1)
  let k := if far then 256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h
    else Ordinary2754.Second.need q z (28+d.val+1) 512-h
  let s := program q d
  reaches (stamps s.first (stampOp q big d far)) s.depth 254 k (if far then 1 else 2)


theorem headAdd {P Q : Tickets} (p : emptyBelow 2 P) (q : emptyBelow 1 Q)
    (a : ℕ → MenuDP.Ticket) :
    emptyBelow 2 (P + chargeN precision (push a Q)) := by
  intro n hn s j
  simp only [Pi.add_apply,chargeN,p n hn,pushRaises a q n hn,mul_zero,zero_add]

theorem headCook (q : ℕ) (d : Fin 4) (big far : Bool) (X : Tickets) (k : ℕ)
    (ok : reaches (stamps (program q d).first (stampOp q big d far))
      (program q d).depth 254 k (if far then 1 else 2) = true) :
    emptyBelow (if far then 1 else 2)
      (cook (stamps (program q d).first (stampOp q big d far))
        (fun i => push (advanceCost q big (firstMenu d far i))) X
        (program q d).depth 254 k) := by
  have base : emptyBelow 0 X := by intro n hn;omega
  have a := cookFloor (stamps (program q d).first (stampOp q big d far))
    (fun i => push (advanceCost q big (firstMenu d far i))) (fun _ => pushRaises _) base
    (program q d).depth 254 k (if far then 1 else 2) ok
  rw [zero_add] at a
  exact a

set_option maxHeartbeats 600000
theorem earlyDirect (q : ℕ) (d : Fin 4) (count : ℕ) (big : Bool)
    (ok : ∀ far,headCheck q d count 0 big far=true) (m : Mask) :
    emptyBelow 2 (initialRows q d count m big) := by
  have u := ok false
  have v := ok true
  simp only [headCheck,Nat.zero_mul,add_zero,Bool.false_eq_true,if_false,if_true] at u v
  simp only [initialRows,initialFees,Bool.false_eq_true,if_false,if_true]
  refine headAdd ?_ ?_ _
  · exact headCook q d big false (stackFees q d m big) _ u
  · exact headCook q d big true (stackFees q d m big) _ v

theorem earlyGrouped (q : ℕ) (d : Fin 4) (count μ : ℕ) (big : Bool)
    (ok : ∀ far,headCheck q d count μ big far=true) (m : Mask) :
    emptyBelow 2 (initialRows4 μ q d count m big) := by
  have u := ok false
  have v := ok true
  simp only [headCheck,Bool.false_eq_true,if_false,if_true] at u v
  simp only [initialRows4,initialFees4,Bool.false_eq_true,if_false,if_true]
  refine headAdd ?_ ?_ _
  · exact headCook q d big false (stackFees4 μ q d m big) _ u
  · exact headCook q d big true (stackFees4 μ q d m big) _ v

theorem checkedFront (r q : ℕ) (d : Fin 4) (b : ℕ) (m : Mask) (hr : r ≤ q-b)
    (ok : ∀ μ ≤ q-b,∀ big far,headCheck q d (q-b) μ big far=true) :
    emptyFront r q d b m 1 := by
  intro big x h _
  have low : x.val < 2 := x.isLt
  split
  · exact earlyDirect q d (q-b) big (ok 0 (Nat.zero_le _) big) m _ low _ _
  unfold groupInitial
  · apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun t ht => ?_
    have tm := mem_range.mp ht
    exact (earlyGrouped q d (q-b) (r+t) big (ok (r+t) (by omega) big) m _ low _ _).le

#print axioms earlyDirect
#print axioms earlyGrouped
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
