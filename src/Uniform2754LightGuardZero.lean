import Uniform2754LightGuardFlag

/-! UNTESTED. The stage one guard reduces to its `G = 0` cells. `fastGuardZero` is `fastGuardSkip` with the innermost loop over
`G` replaced by the single value `G = 0`; `fastGuardSkip_eq_zero` shows they agree, because the only other value in the range is
`G = 1`, whose cell is `guardCell_flag_one`. A kernel check of the stage one square can therefore skip every `G = 1` cell.
No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def fastGuardZero (s : Setup) (l i : Nat) :=
  let a := (Setup.age s.u 1).1
  let b := (Setup.age s.u 1).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      decide (s.state 1 l i g 0 F 0 0 * (a + b*1)^(s.q-(l+i+g)) < large) &&
        (decide (9 < l) ||
          decide (skipDot (fastSample s a b) l i g F 0 (bounds (s.stage 1) l) + 2^500 ≤ large))

theorem fastGuardSkip_eq_zero (s : Setup) (l i : Nat) : fastGuardSkip s l i = fastGuardZero s l i := by
  dsimp only [fastGuardSkip, fastGuardZero]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h g hg) F hF) 0
      (List.mem_range.mpr (by omega))
    exact h1
  · intro h
    apply List.all_eq_true.mpr
    intro g hg
    apply List.all_eq_true.mpr
    intro F hF
    apply List.all_eq_true.mpr
    intro G hG
    have hG' : G < min g 1 + 1 := List.mem_range.mp hG
    have h0 := List.all_eq_true.mp (List.all_eq_true.mp h g hg) F hF
    by_cases hz : G = 0
    · subst hz
      exact h0
    · have e : G = 1 := by omega
      subst e
      exact guardCell_flag_one s (Setup.age s.u 1).1 (Setup.age s.u 1).2 l i g F

#print axioms fastGuardSkip_eq_zero
end WarmCore.Intake.Light.Stream
