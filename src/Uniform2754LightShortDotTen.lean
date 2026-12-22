import Uniform2754LightShortDot

/-! UNTESTED. The ten row assembly for `shortDots_cube`. For `18 <= s.q <= 28` every layer `l < 10` has exactly ten columns
(`min (s.q-l) 9 + 1 = 10`), so the cube guard of the second stage follows from `(List.range 10).all (shortDot s l)` for the
ten layers `l < 10`, with no case split on `s.q`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem shortDots_cube_ten (s : Setup) (hq : s.q ≤ 28) (hq18 : 18 ≤ s.q)
    (hab : (Setup.age s.u 2).1 + (Setup.age s.u 2).2 ≤ 4096)
    (rows : ∀ l, l < 10 → (List.range 10).all (shortDot s l) = true) :
    cubeGuard s 2 (s.state 2) = true := by
  apply shortDots_cube s hq hab
  apply List.all_eq_true.mpr
  intro l hl
  have lt : l < 10 := by
    have := List.mem_range.mp hl
    omega
  have e : min (s.q-l) 9 + 1 = 10 := by omega
  rw [e]
  exact rows l lt

#print axioms shortDots_cube_ten
end WarmCore.Intake.Light.Stream
