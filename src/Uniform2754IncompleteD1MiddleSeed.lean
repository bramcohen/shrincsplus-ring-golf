import Uniform2754IncompleteD1FifthFlow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def seedRow (r : Row) : Row := ⟨r.width,r.lanes,7⟩

def clearSeed (f : State → ℚ) (s : State) := f {s with flags := 0}

theorem middleReward {r : Row} (start : r.start = 0) (block : 4 < r.block)
    (last : 4 < r.last) (p : Price) (f : State → ℚ) (c k : ℕ) (v : Move)
    (free : v.extra = false) :
    reward p r 4 f (jumpOut r c k) {} v =
      reward p (seedRow r) 4 (clearSeed f) (jumpOut (seedRow r) c k) {} v := by
  have openRow : closing (seedRow r) 4 = false := rfl
  have init : (seedRow r).start = 0 := by simp [seedRow,Row.start,Row.block]
  simp only [reward,amount,multiplier,clearSeed,target,jumpOut,jumpGroup,start,init,free,
    show ¬4 ≥ r.block from block.not_ge,fifthOpen last,openRow,decide_false,
    Bool.false_and,Bool.and_false,Bool.false_or,Bool.false_eq_true,if_false,if_true]

theorem middlePair {r : Row} (start : r.start = 0) (c k : ℕ) :
    fifthPair r (jumpOut r c k) k =
      fifthPair (seedRow r) (jumpOut (seedRow r) c k) k := by
  have init : (seedRow r).start = 0 := by simp [seedRow,Row.start,Row.block]
  simp only [fifthPair,jumpOut,State.slots,State.total,jumpGroup,start,init,if_true]
  rfl

theorem middleStep {r : Row} (start : r.start = 0) (block : 4 < r.block)
    (last : 4 < r.last) (lo : 1 < r.width) (hi : r.width ≤ 64)
    (p : Price) (f : State → ℚ) (c k : ℕ) :
    step p r 4 f (jumpOut r c k) =
      step p (seedRow r) 4 (clearSeed f) (jumpOut (seedRow r) c k) := by
  have eq : (jumpOut r c k).reset r 4 = jumpOut r c k := by simp [State.reset,start]
  have old : 4 < (seedRow r).last := by change 4 < 7; decide
  have young : (seedRow r).last < 8 := by change 7 < 8; decide
  rw [fifthStep lo hi last p _ _ eq rfl rfl,
    fifthStep (r:=seedRow r) lo hi old p _ _ (fifthReset old young c k) rfl rfl]
  apply congrArg₂ (· + ·)
  · apply congrArg (binomial k)
    funext j
    simp only [fifthIdle,show (jumpOut r c k).center = k from rfl,
      show (jumpOut (seedRow r) c k).center = k from rfl]
    split
    · rfl
    exact middleReward start block last p f c k _ rfl
  simp only [fifthExtra,show (jumpOut r c k).slots r true = r.lanes-c from rfl,
    show (jumpOut (seedRow r) c k).slots (seedRow r) true = r.lanes-c from rfl,
    show (jumpOut r c k).center = k from rfl,show (jumpOut (seedRow r) c k).center = k from rfl]
  split
  · rw [middlePair start]
    exact middleReward start block last p f c k _ rfl
  rfl

#print axioms middleStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
