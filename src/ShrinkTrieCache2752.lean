import ShrinkTrieOffers2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def cachedStep (q u capN shiftMask3 : Nat)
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
      (List.range 48).all fun r =>
        decide (fieldAt 144 ap.2 r ≤ 2 ^ 68 * pairLane tp (r + 1)))
  else true

theorem cached_eq (q u capN shiftMask3 : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) :
    cachedStep q u capN shiftMask3 rad quota sb j b cur =
      sparseStep q u capN shiftMask3 rad quota sb j b cur := by
  funext i
  by_cases h : supportedB q j (getState sb i) = true
  · simp only [cachedStep, sparseStep, h, if_true, offers_eq, checkStepFast, stepAccFast]
  · simp only [cachedStep, sparseStep, if_neg h]

#print axioms cached_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
