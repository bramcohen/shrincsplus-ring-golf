import Uniform2754ChainWarmProofTraceLight

/-! UNTESTED. A missing occupancy fibre vanishes at both guard radices. -/
namespace WarmCore.Intake.Light
open Token

private theorem sumMissing (n : Nat) : accumulate (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [accumulate, ih, Nat.add_zero]

theorem foldAge_missing (W : Occupancy) (q a b R l i g F G : Nat)
    (h : ∀ c C, W l i g c F G C = 0) :
    foldAge W q a b R l i g F G = 0 := by
  simp only [foldAge, h, Nat.zero_mul, sumMissing]

theorem Setup.missing_next (s : Setup) (n l i : Nat) (h : 9 < l+i) (g F G c C : Nat) :
    s.state (n+1) l i g c F G C = 0 := by
  simp only [Setup.state, clip, if_pos h]

theorem aged_missing (W : Occupancy) (q a b l i g F G : Nat)
    (h : ∀ c C, W l i g c F G C = 0) :
    Flow.aged W q a b l i g F G = 0 := by
  unfold Flow.aged
  rw [Flow.memo_eq]
  exact foldAge_missing W q a b _ l i g F G h

#print axioms aged_missing
#print axioms Setup.missing_next
end WarmCore.Intake.Light
