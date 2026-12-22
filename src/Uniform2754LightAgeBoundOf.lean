import Uniform2754LightDotOnly
import Uniform2754LightAgeLimit
import Uniform2754LightStageOneFold

/-! UNTESTED. `AgeBound s` from the general bound `age_guard_lt`: with `n = 0` and `G = 0` the folded age sum of `s.state 1`
is the packed term of the guard (`foldAge_state_one` at radix one), so it is below `large` whenever `s.q <= 28` and the age pair of
stage one sums to at most `4096`. `squareDot_test_of` is then the stage one first successor test from the dot cells alone.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

theorem ageBound_of (s : Setup) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u 1).1 + (Setup.age s.u 1).2 ≤ 4096) : AgeBound s := by
  intro l i g F
  have h : foldAge (s.state 1) s.q (Setup.age s.u 1).1 (Setup.age s.u 1).2 1 l i g F 0 < large :=
    age_guard_lt s 0 (Setup.age s.u 1).1 (Setup.age s.u 1).2 l i g F 0 hq hab
  have e := foldAge_state_one s (Setup.age s.u 1).1 (Setup.age s.u 1).2 1 l i g F 0
  rw [e] at h
  exact h

theorem squareDot_test_of (s : Setup) (hq : s.q ≤ 28)
    (hab : (Setup.age s.u 1).1 + (Setup.age s.u 1).2 ≤ 4096) (hd : squareDot s = true) :
    s.test 1 = true :=
  squareDot_test s (ageBound_of s hq hab) hd

#print axioms ageBound_of
#print axioms squareDot_test_of
end WarmCore.Intake.Light.Stream
