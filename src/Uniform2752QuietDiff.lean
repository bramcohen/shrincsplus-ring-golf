import Uniform2752QuietSilent

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twelfth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the signed site difference `d = x - y` modulo `2049`).
Statement first. `sdiff x y = (x.val + 2049 - y.val) % 2049`.
`sdiff_eq_zero`: `sdiff x y = 0 ↔ x = y`.
`nat_step_diff`: the pure `ℕ` form. `step_eq_iff`: `step x b = step y c ↔ (2 * sdiff x y + b.toNat) % 2049 = c.toNat`.
`emit_silent_diff`: `emit x b y c = .silent` iff
`sdiff x y ≠ 0`, `(2*d + b.toNat) % 2049 ≠ c.toNat`, `(2*d + b.toNat) % 2049 ≠ (!c).toNat`,
`(2*d + (!b).toNat) % 2049 ≠ (!c).toNat`, where `d = sdiff x y`.
The hypotheses are jointly satisfiable (any sites and bits). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Signed site difference modulo `2049`. -/
def sdiff (x y : Site) : ℕ := (x.val + 2049 - y.val) % 2049

theorem sdiff_eq_zero (x y : Site) : sdiff x y = 0 ↔ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.ext_iff]
  unfold sdiff
  omega

theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem nat_step_diff (x y b c : ℕ) (hx : x < 2049) (hy : y < 2049) (hb : b ≤ 1) (hc : c ≤ 1) :
    (2 * x + b) % 2049 = (2 * y + c) % 2049 ↔ (2 * ((x + 2049 - y) % 2049) + b) % 2049 = c := by
  omega

theorem step_eq_iff (x y : Site) (b c : Bool) :
    step x b = step y c ↔ (2 * sdiff x y + b.toNat) % 2049 = c.toNat := by
  have h := nat_step_diff x.val y.val b.toNat c.toNat x.isLt y.isLt (toNat_le b) (toNat_le c)
  have e : step x b = step y c ↔ (step x b).val = (step y c).val := Fin.ext_iff
  rw [e, step_val x b, step_val y c]
  exact h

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
