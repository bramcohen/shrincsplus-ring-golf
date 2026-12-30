import ShrinkGuardRow2752
import ShrinkGuardNine2752

/-! Shrink2752.md, Guard row traversal. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule
open ShrinkGuard2752 Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 1400000

def swept (q : ℕ) (g : NatBank) (s : Mix.State) (tp : ℕ × ℕ) :=
  canonNat s.k fun k => canonNat (s.x+s.y) fun z =>
  canonNat s.h fun h => canonNat s.w fun w =>
  canonNat tp.1 fun top => canonNat tp.2 fun panel =>
    let a : Mix.State := ⟨k,z,0,h,w⟩
    rowTest (weights q a) (bankRows g k) (pairLane (top,panel)) (guardDen q a)

theorem swept_eq (q : ℕ) (g : NatBank) (s : Mix.State) (tp : ℕ × ℕ) :
    swept q g s tp = keyed q g s tp := by
  simp only [swept, keyed, canonNat_eq, rowTest_eq]

def sweepAt (q : ℕ) (sb g : NatBank) (b : PairBank) (i : ℕ) :=
  let s := getState sb i
  if supportedB q 11 s then swept q g s (b.get i) else true

theorem sweepAt_eq (q : ℕ) (sb g : NatBank) (b : PairBank) :
    sweepAt q sb g b = keyedAt q sb g b := by
  funext i
  simp only [sweepAt, keyedAt, swept_eq]

theorem sweepNine (q : ℕ) (sb g : NatBank) (b : PairBank)
    (h : checkRange 0 2002 (scheduled 9 stateByRank9 (sweepAt q sb g b)) = true) :
    checkRange 0 2002 (checkGuardAt q sb g b) = true := by
  rw [sweepAt_eq] at h
  exact guardsNine q sb g b h

#print axioms swept_eq
#print axioms sweepAt_eq
#print axioms sweepNine
end Uniform2754.ChainDetailed.Product.CellCommon.GuardSchedule
