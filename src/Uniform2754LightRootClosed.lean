import Uniform2754LightRootJoin
import Uniform2754LightRootSample
import Uniform2754LightRootFeed

/-! UNTESTED. The root test with closed dot terms: each `feed .. n 0 0` of `rootCheap` is the sample at `l-n` (`feed_root`),
which is the closed form of `sample_start_root`, so the guard sum has no reference to `Flow.sample` or `entries`.
`rootClosed s = true` implies `rootCheap s = true`, hence `Setup.test 0` through `rootCheap_test`. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

def rootClosed (s : Setup) : Bool :=
  (List.range (s.q+1)).all fun l =>
    (List.range (s.q-l+1)).all fun i =>
      (List.range (min i 1+1)).all fun F =>
        decide (Flow.start digit s.u s.q s.early s.late l i 0 0 F 0 0 *
            ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*1)^(s.q-(l+i)) < large) &&
          (decide (9 < l) ||
            decide (accumulate (fun n =>
              ((Bits.part 1024 (Flow.start digit s.u s.q s.early s.late (l-n) i 0 0 F 0 0 *
                  ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*large)^(s.q-((l-n)+i))) n +
                ((Setup.age s.u 0).1^(s.q-((l-n)+i+0)) - 1)) / (Setup.age s.u 0).1^(s.q-((l-n)+i+0))) *
                bounds (s.stage 0) l n 0) (l+1) + 2^500 ≤ large))

theorem rootClosed_rootCheap (s : Setup) (h : rootClosed s = true) : rootCheap s = true := by
  unfold rootClosed at h
  unfold rootCheap
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro F hF
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h l hl) i hi) F hF
  have cong : accumulate (fun n => WarmCore.Intake.feed
        (Flow.sample (s.state 0) s.q (Setup.age s.u 0).1 (Setup.age s.u 0).2) l i 0 F 0 n 0 0 *
          bounds (s.stage 0) l n 0) (l+1) =
      accumulate (fun n =>
        ((Bits.part 1024 (Flow.start digit s.u s.q s.early s.late (l-n) i 0 0 F 0 0 *
            ((Setup.age s.u 0).1 + (Setup.age s.u 0).2*large)^(s.q-((l-n)+i))) n +
          ((Setup.age s.u 0).1^(s.q-((l-n)+i+0)) - 1)) / (Setup.age s.u 0).1^(s.q-((l-n)+i+0))) *
          bounds (s.stage 0) l n 0) (l+1) := by
    apply Flow.accumulate_congr
    intro n
    rw [WarmCore.Intake.feed_root]
    exact congrArg (fun x => x * bounds (s.stage 0) l n 0)
      (Flow.sample_start_root digit s.u s.q s.early s.late _ _ (l-n) i F n)
  rw [cong]
  exact row

theorem rootClosed_test (s : Setup) (h : rootClosed s = true) : s.test 0 = true :=
  rootCheap_test s (rootClosed_rootCheap s h)

#print axioms rootClosed_rootCheap
#print axioms rootClosed_test
end WarmCore.Intake.Light
