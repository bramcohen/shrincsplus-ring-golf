import ShrinkGuardOrder2752

/-! Shrink2752.md, Regroup guard slices by the unused coordinate. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

theorem reverseNine :
    checkRange 0 (numStates 9) (reverseAt 9 stateByRank9) = true := by
  decide +kernel

theorem guardsNine (q : ℕ) (sb g : NatBank) (b : PairBank)
    (h : checkRange 0 2002 (scheduled 9 stateByRank9 (keyedAt q sb g b)) = true) :
    checkRange 0 2002 (checkGuardAt q sb g b) = true :=
  guards 9 q stateByRank9 sb g b checkRankInv9_ok reverseNine h

#print axioms reverseNine
#print axioms guardsNine
end Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule
