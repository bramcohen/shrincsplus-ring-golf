import ShrinkDigit2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

def leaf (q u capN mask : Nat) (sb : NatBank) (eb : EdgeBank)
    (next : PairBank) (i : Nat) : Nat × Nat :=
  canonNat (i/4) fun qr =>
    let shift := i%4
    let role := qr%3
    let r5 := qr/3
    if r5 ≥ numStates capN then (0,0) else
    let cs := getState sb r5
    if !(activeContractCoreB q capN 3 cs.k cs.x cs.y cs.h role cs.w &&
        activeShiftB mask 3 shift) then (0,0) else
    convolve capN next cs.k cs.x cs.y cs.h cs.w shift
      (eb.get (groupIdx (shapeOf u 3) role cs.k cs.h))

theorem active {a b : Bool} (ha : ¬ (!(a && b)) = true) : a = true := by
  cases a <;> simp_all

theorem leaf_eq {q u capN : Nat} {sb : NatBank} {eb : EdgeBank} {next : PairBank}
    (mask : Nat) (hcap : capN = min q 9) (hinv : checkRankInv capN sb = true)
    (hwf : checkRange 0 (numStates capN) (checkWellFormedAt q sb 4 next) = true)
    (hm : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN 3 sb eb) = true) :
    leaf q u capN mask sb eb next =
      contractLeaf q u capN mask 3 sb eb panelOnes panelMask next := by
  funext i
  simp only [leaf, canonNat_eq, contractLeaf, if_true]
  split
  · rfl
  split
  next => rfl
  next ha =>
    exact convolve_eq _ _ _ _ _ _ _ _ _ (Nat.mod_lt i (by decide : 0 < 4))
      (ready_of_meta (j := 3) hcap hinv hwf hm (active ha))

#print axioms active
#print axioms leaf_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
