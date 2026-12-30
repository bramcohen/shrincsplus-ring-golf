import ShrinkPacked2752
import ShrinkWellFormed2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def packedStep (q u capN shiftMask3 : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) (i : Nat) : Bool :=
  let s := getState sb i
  if supportedB q j s then
    let ro := offers q u rad quota j s
    let hits := ro.2.all fun tm => hit b (contractDepth capN j) (addr capN j s tm)
    let wtOk := ro.2.all (checkTermFastOk q capN shiftMask3 j s)
    let t := termsAccFast capN j b s ro.2
    let ap := (ro.1 + t.1, ro.1 * panelOnes + t.2)
    let tp := cur.get i
    hits && (wtOk && decide (ap.1 < R144) &&
      decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
      panel ap.2 tp)
  else true

theorem packed_eq (q u capN mask : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) :
    packedStep q u capN mask rad quota sb j b cur =
      sparseStep q u capN mask rad quota sb j b cur := by
  rw [← cached_eq]
  funext i
  simp only [packedStep, cachedStep, panel_eq, oldPanel]

def joint (q u capN mask : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) (i : Nat) :=
  quickWellFormedAt q sb j cur i && packedStep q u capN mask rad quota sb j b cur i

theorem split_joint (q u capN mask : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) (n : Nat)
    (h : checkRange 0 n (joint q u capN mask rad quota sb j b cur) = true) :
    checkRange 0 n (checkWellFormedAt q sb j cur) = true ∧
    checkRange 0 n (sparseStep q u capN mask rad quota sb j b cur) = true := by
  constructor
  · refine checkRange_of_forall fun i hi => ?_
    have e := checkRange_zero h hi
    rw [joint, Bool.and_eq_true] at e
    exact quickWellFormedAt_sound q sb j cur i e.1
  · refine checkRange_of_forall fun i hi => ?_
    have e := checkRange_zero h hi
    rw [joint, Bool.and_eq_true, packed_eq] at e
    exact e.2

#print axioms packed_eq
#print axioms split_joint
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
