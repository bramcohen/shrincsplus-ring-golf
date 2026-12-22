import Uniform2754LightRootFast
import Uniform2754LightRootDot

/-! UNTESTED. The cheaper root test: the guard `enough` is replaced by its single-term form from `dot_start_scan`, a sum over
`n <= l` of `feed .. n 0 0 * A n 0` with no sum over `t`. `rootCheap s = true` implies `rootFast s = true`, hence
`Setup.test 0` through `rootFast_test`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

def rootCheap (s : Setup) : Bool :=
  (List.range (s.q+1)).all fun l =>
    (List.range (s.q-l+1)).all fun i =>
      (List.range (min i 1+1)).all fun F =>
        decide (Flow.start digit s.u s.q s.early s.late l i 0 0 F 0 0 *
            ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*1)^(s.q-(l+i)) < large) &&
          (decide (9 < l) ||
            decide (accumulate (fun n => WarmCore.Intake.feed
              (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0 n 0 0 *
                bounds (s.stage 0) l n 0) (l+1) + 2^500 ≤ large))

theorem rootCheap_rootFast (s : Setup) (h : rootCheap s = true) : rootFast s = true := by
  unfold rootCheap at h
  unfold rootFast
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro F hF
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h l hl) i hi) F hF
  have ds : WarmCore.Intake.dot l (WarmCore.Intake.entries
      (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0) (bounds (s.stage 0) l) =
      accumulate (fun n => WarmCore.Intake.feed
        (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0 n 0 0 *
          bounds (s.stage 0) l n 0) (l+1) :=
    Flow.dot_start_scan digit s.u s.q s.early s.late _ _ l i F (bounds (s.stage 0) l)
  have e2 : Flow.enough (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2)
      (bounds (s.stage 0)) l i 0 F 0 =
      decide (accumulate (fun n => WarmCore.Intake.feed
        (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0 n 0 0 *
          bounds (s.stage 0) l n 0) (l+1) + 2^500 ≤ large) := by
    unfold Flow.enough
    rw [ds]
  rw [e2]
  exact row

theorem rootCheap_test (s : Setup) (h : rootCheap s = true) : s.test 0 = true :=
  rootFast_test s (rootCheap_rootFast s h)

#print axioms rootCheap_rootFast
#print axioms rootCheap_test
end WarmCore.Intake.Light
