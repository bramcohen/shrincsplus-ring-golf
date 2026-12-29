import Uniform2752ReaderDispatch

/-! Clear the output mark on a prescribed gate. In particular a
prescribed chain step still pays the full high fee when open. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Single
open Uniform2754.Menu (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

def clear : Single → Single
  | .skip => .skip
  | .middle l _ => .middle l none
  | .quarter l _ => .quarter l none
  | .owner _ => .owner none
  | .join _ => .join none
  | .judge _ => .judge none
  | .chain _ => .chain none
  | .start _ => .start none

def marked (s : Single) (free : Prop) := if free then s else s.clear

theorem mark (s : Single) (free : Prop) (w : Answer) :
    (s.marked free).action.bid.target w ↔ free ∧ s.action.bid.target w := by
  by_cases h : free
  · simp only [marked, h, if_true, true_and]
  rw [marked, if_neg h, iff_false_intro h, false_and]
  cases s <;> simp [clear, action, Action.bid, Action.draw, Action.projected, silentBid]

theorem price (s : Single) (free : Prop) :
    let a := (s.marked free).action.bid
    let b := s.action.bid
    a.lowFee = b.lowFee ∧ a.middleLive = b.middleLive ∧ a.highFee = b.highFee := by
  unfold marked
  split
  · exact ⟨rfl,rfl,rfl⟩
  · cases s <;> exact ⟨rfl,rfl,rfl⟩

end
end Uniform2754.Compiler.Tape.ReaderService.Single
