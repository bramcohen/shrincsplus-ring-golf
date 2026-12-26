import Uniform2752QuietSilent

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twelfth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the signed site difference `d = x - y` modulo `2049`).
Statement first. `sdiff x y = (x.val + 2049 - y.val) % 2049`.
`sdiff_eq_zero`: `sdiff x y = 0 ↔ x = y`.
`step_eq_iff`: `step x b = step y c ↔ (2 * sdiff x y + b.toNat) % 2049 = c.toNat`.
`emit_silent_diff`: `emit x b y c = .silent` iff
`sdiff x y ≠ 0`, `(2*d + b.toNat) % 2049 ≠ c.toNat`, `(2*d + b.toNat) % 2049 ≠ (!c).toNat`,
`(2*d + (!b).toNat) % 2049 ≠ (!c).toNat`, where `d = sdiff x y`.
The hypotheses are jointly satisfiable (any sites and bits). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false

/-- Signed site difference modulo `2049`. -/
def sdiff (x y : Site) : ℕ := (x.val + 2049 - y.val) % 2049

theorem sdiff_eq_zero (x y : Site) : sdiff x y = 0 ↔ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.ext_iff]
  unfold sdiff
  omega

theorem step_eq_iff (x y : Site) (b c : Bool) :
    step x b = step y c ↔ (2 * sdiff x y + b.toNat) % 2049 = c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have hc : c.toNat ≤ 1 := by cases c <;> simp
  rw [Fin.ext_iff, step_val, step_val]
  unfold sdiff
  omega

theorem emit_silent_diff (x y : Site) (b c : Bool) :
    emit x b y c = .silent ↔
      (sdiff x y ≠ 0 ∧ (2 * sdiff x y + b.toNat) % 2049 ≠ c.toNat ∧
        (2 * sdiff x y + b.toNat) % 2049 ≠ (!c).toNat ∧
        (2 * sdiff x y + (!b).toNat) % 2049 ≠ (!c).toNat) := by
  rw [emit_silent_iff]
  simp only [ne_eq, step_eq_iff, sdiff_eq_zero]

#print axioms sdiff_eq_zero
#print axioms step_eq_iff
#print axioms emit_silent_diff
end Short2755.Primary.RootGame.Alias29.Reentry
