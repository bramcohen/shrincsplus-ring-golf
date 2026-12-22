import Uniform2754LightEnoughBounded
import Uniform2754LightStartZero
import Uniform2754ChainWarmProofTraceLight

/-! UNTESTED. Stage zero only needs the rows `g = G = 0`. The stage-zero state is `Flow.start digit ..`, which is zero off
`g = c = G = C = 0`. For a row with `g != 0` the folded age sum is zero (`foldAge_start_zero`) and `enough` holds by
`enough_sample_bounded`, because `feed` reads the samples only at `g' >= g >= 1`, where `aged` is zero (`aged_start_zero`).
`G != 0` forces `g != 0`. So `rootTest` (rows `g = 0`, `G = 0`, any `l, i, F`) implies `Setup.test 0`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

def rootTest (s : Setup) : Bool :=
  (List.range (s.q+1)).all fun l =>
    (List.range (s.q-l+1)).all fun i =>
      (List.range (min i 1+1)).all fun F =>
        decide (foldAge (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2 1 l i 0 F 0 < large) &&
          (decide (9 < l) ||
            Flow.enough (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2)
              (bounds (s.stage 0)) l i 0 F 0)

theorem rootTest_test (s : Setup) (h : rootTest s = true) : s.test 0 = true := by
  have e : s.state 0 = Flow.start digit s.u s.q s.early s.late := rfl
  show guards s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2 (s.state 0) (bounds (s.stage 0)) = true
  unfold guards
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro g hg
  apply List.all_eq_true.mpr
  intro F hF
  apply List.all_eq_true.mpr
  intro G hG
  by_cases g0 : g = 0
  · subst g0
    have hG0 : G = 0 := by
      have := List.mem_range.mp hG
      omega
    subst hG0
    unfold rootTest at h
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h l hl) i hi) F hF
  · apply Bool.and_eq_true.mpr
    constructor
    · rw [e, Flow.foldAge_start_zero digit s.u s.q s.early s.late _ _ 1 l i g F G (Or.inl g0)]
      apply decide_eq_true
      unfold large
      exact Nat.pow_pos (by decide)
    · apply Bool.or_eq_true.mpr
      right
      apply Flow.enough_sample_bounded
      intro l' g' G' _ hg0 _ _ _
      rw [e]
      exact Flow.aged_start_zero digit s.u s.q s.early s.late _ _ l' i g' F G' (Or.inl (by omega))

#print axioms rootTest_test
end WarmCore.Intake.Light
