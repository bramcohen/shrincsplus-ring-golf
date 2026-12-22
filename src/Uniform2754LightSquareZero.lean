import Uniform2754LightGuardZero

/-! UNTESTED. The stage one square check over the `G = 0` cells only. `squareZero` is `squareSkip` with `fastGuardZero` in
place of `fastGuardSkip` (`squareZero_eq`, by `fastGuardSkip_eq_zero`), and `squareZero s = true` gives `s.test 1 = true`
(`squareZero_test`), so a concrete setup need only evaluate the `G = 0` cells. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def squareZero (s : Setup) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => fastGuardZero s l i

theorem squareZero_eq (s : Setup) : squareZero s = squareSkip s := by
  simp only [squareZero, squareSkip, fastGuardSkip_eq_zero]

theorem squareZero_test (s : Setup) (h : squareZero s = true) : s.test 1 = true :=
  squareSkip_test s (by rw [← squareZero_eq]; exact h)

#print axioms squareZero_test
end WarmCore.Intake.Light.Stream
