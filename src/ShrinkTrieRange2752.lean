import ShrinkTrieTerms2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact

def sparseStep (q u capN shiftMask3 : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (j : Nat) (b cur : PairBank) (i : Nat) : Bool :=
  let s := getState sb i
  if supportedB q j s then
    ((rawOffers q u rad quota j s).2.all fun tm => hit b (contractDepth capN j) (addr capN j s tm)) &&
    checkStepFast q u capN shiftMask3 rad quota sb panelOnes j b cur i
  else true

theorem sparse_range (q u capN shiftMask3 : Nat)
    (rad : Nat → Nat → Nat → Nat) (quota : Nat → List (Nat × Nat × Nat))
    (sb : NatBank) (eb : EdgeBank) (j : Nat) (b cur next : PairBank)
    (hinv : checkRankInv capN sb = true)
    (ha : audit (contractLeaf q u capN shiftMask3 j sb eb panelOnes panelMask next)
      (contractDepth capN j) 0 1 b = true)
    (hm : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sb eb) = true)
    (hc : checkRange 0 (numStates capN) (sparseStep q u capN shiftMask3 rad quota sb j b cur) = true) :
    checkRange 0 (numStates capN)
      (checkStepAt q u capN rad quota sb eb panelOnes panelMask j cur next) = true := by
  refine checkStepFast_to_checkStep q u capN shiftMask3 rad quota sb eb j
    (buildContractBank q u capN shiftMask3 j sb eb panelOnes panelMask next)
    cur next hinv rfl hm (checkRange_of_forall fun i hi => ?_)
  have h := checkRange_zero hc hi
  by_cases hs : supportedB q j (getState sb i) = true
  · simp only [sparseStep, hs, if_true, Bool.and_eq_true] at h
    have hf := h.2
    simp only [checkStepFast, hs, if_true] at hf ⊢
    have wt := hf
    simp only [Bool.and_eq_true] at wt
    have te := terms_eq _ q capN shiftMask3 j b (getState sb i)
      (rawOffers q u rad quota j (getState sb i)).2 ha wt.1.1.1 h.1
    simp only [stepAccFast, te] at hf
    exact hf
  · simp only [checkStepFast, if_neg hs]

#print axioms sparse_range
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
