import Uniform2754LightRootScan
import Uniform2754LightStageOneOff

/-! UNTESTED. The folded age sum of an occupancy supported on `c = C = 0` is its single term. `foldAge_scan` is the generic
form of `foldAge_start_scan`: if `W k i g c F G C = 0` whenever `c != 0` or `C != 0`, then for every radix `R`
`foldAge W q a b R k i g F G = W k i g 0 F G 0 * (a + b*R)^(q-(k+i+g))`. With `state_one_off` this gives the stage one forms
`foldAge_state_one` and `aged_state_one` (radix `large`), removing the inner age fold for the stage one guard. No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem foldAge_scan (W : Occupancy) (q a b R k i g F G : Nat)
    (h : ∀ c C, c ≠ 0 ∨ C ≠ 0 → W k i g c F G C = 0) :
    WarmCore.Intake.foldAge W q a b R k i g F G = W k i g 0 F G 0 * (a + b*R)^(q-(k+i+g)) := by
  unfold WarmCore.Intake.foldAge
  have outer : ∀ c, 0 < c →
      WarmCore.Token.accumulate (fun C => W k i g c F G C *
        (a^c * ((1+4*R)^C * ((1+2*R)^(c-C) * (a+b*R)^(q-(k+i+g+c)))))) (min c 1+1) = 0 := by
    intro c hc
    apply accumulate_eq_zero_of
    intro C
    rw [h c C (Or.inl (by omega)), Nat.zero_mul]
  rw [accumulate_first _ _ outer]
  have inner : ∀ C, 0 < C →
      W k i g 0 F G C * (a^0 * ((1+4*R)^C * ((1+2*R)^(0-C) * (a+b*R)^(q-(k+i+g+0))))) = 0 := by
    intro C hC
    rw [h 0 C (Or.inr (by omega)), Nat.zero_mul]
  rw [accumulate_first _ _ inner]
  simp

#print axioms foldAge_scan
end WarmCore.Intake.Flow

namespace WarmCore.Intake.Light
open Token

theorem foldAge_state_one (s : Setup) (a b R k i g F G : Nat) :
    foldAge (s.state 1) s.q a b R k i g F G = s.state 1 k i g 0 F G 0 * (a + b*R)^(s.q-(k+i+g)) :=
  Flow.foldAge_scan (s.state 1) s.q a b R k i g F G (fun c C h => state_one_off s k i g c F G C h)

theorem aged_state_one (s : Setup) (a b k i g F G : Nat) :
    Flow.aged (s.state 1) s.q a b k i g F G = s.state 1 k i g 0 F G 0 * (a + b*large)^(s.q-(k+i+g)) := by
  simp only [Flow.aged, Flow.memo_eq]
  exact foldAge_state_one s a b large k i g F G

#print axioms foldAge_state_one
#print axioms aged_state_one
end WarmCore.Intake.Light
