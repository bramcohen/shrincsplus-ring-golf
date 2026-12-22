import Uniform2754LightRootGuard
import Uniform2754LightRootScan

/-! UNTESTED. The root test with the folded age sum replaced by its closed form (`foldAge_start_scan`): the first conjunct of
each row `g = G = 0` becomes `start .. l i 0 0 F 0 0 * (a + b*1)^(q-(l+i)) < large`, with no sum over `c, C`.
`rootFast s = true` implies `rootTest s = true`, hence `Setup.test 0` through `rootTest_test`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

def rootFast (s : Setup) : Bool :=
  (List.range (s.q+1)).all fun l =>
    (List.range (s.q-l+1)).all fun i =>
      (List.range (min i 1+1)).all fun F =>
        decide (Flow.start digit s.u s.q s.early s.late l i 0 0 F 0 0 *
            ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*1)^(s.q-(l+i)) < large) &&
          (decide (9 < l) ||
            Flow.enough (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2)
              (bounds (s.stage 0)) l i 0 F 0)

theorem rootFast_rootTest (s : Setup) (h : rootFast s = true) : rootTest s = true := by
  unfold rootTest
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro F hF
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (by unfold rootFast at h; exact h) l hl) i hi) F hF
  have fa : foldAge (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2 1 l i 0 F 0 =
      Flow.start digit s.u s.q s.early s.late l i 0 0 F 0 0 *
        ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*1)^(s.q-(l+i)) :=
    Flow.foldAge_start_scan digit s.u s.q s.early s.late _ _ 1 l i F
  rw [fa]
  exact row

theorem rootFast_test (s : Setup) (h : rootFast s = true) : s.test 0 = true :=
  rootTest_test s (rootFast_rootTest s h)

#print axioms rootFast_rootTest
#print axioms rootFast_test
end WarmCore.Intake.Light
