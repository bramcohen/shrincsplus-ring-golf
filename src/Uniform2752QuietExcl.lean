import Uniform2752QuietDiff

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-third step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the table of excluded transitions of a noncentral helper, "(1024,1), (1025,0), (1025,1) for `c = 0`; (1025,0), (1024,1),
(1024,0) for `c = 1`").
Statement first. `Excl d b c` (`d` the signed site difference, `b` the helper bit, `c` the target bit):
`Excl d true false := d = 1024 ∨ d = 1025`, `Excl d false false := d = 1025`,
`Excl d false true := d = 1025 ∨ d = 1024`, `Excl d true true := d = 1024`.
`diff_silent_iff`: for `d < 2049`, the four silence conditions of `emit_silent_diff` hold iff `d ≠ 0 ∧ ¬ Excl d b c`.
`emit_silent_excl`: `emit x b y c = .silent ↔ sdiff x y ≠ 0 ∧ ¬ Excl (sdiff x y) b c`.
The hypotheses are jointly satisfiable (any `d < 2049`, bits, sites). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Excluded (non-silent, noncentral) source offsets for helper bit `b` and target bit `c`. -/
def Excl (d : ℕ) : Bool → Bool → Prop
  | true, false => d = 1024 ∨ d = 1025
  | false, false => d = 1025
  | false, true => d = 1025 ∨ d = 1024
  | true, true => d = 1024

theorem res_a (d : ℕ) (hd : d < 2049) : (2 * d) % 2049 = 0 ↔ d = 0 := by omega
theorem res_b (d : ℕ) (hd : d < 2049) : (2 * d) % 2049 = 1 ↔ d = 1025 := by omega
theorem res_c (d : ℕ) (hd : d < 2049) : (2 * d + 1) % 2049 = 0 ↔ d = 1024 := by omega
theorem res_d (d : ℕ) (hd : d < 2049) : (2 * d + 1) % 2049 = 1 ↔ d = 0 := by omega

theorem diff_silent_iff (d : ℕ) (hd : d < 2049) (b c : Bool) :
    (d ≠ 0 ∧ (2 * d + b.toNat) % 2049 ≠ c.toNat ∧ (2 * d + b.toNat) % 2049 ≠ (!c).toNat ∧
      (2 * d + (!b).toNat) % 2049 ≠ (!c).toNat) ↔ (d ≠ 0 ∧ ¬ Excl d b c) := by
  cases b <;> cases c <;>
    simp only [Excl, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, Nat.add_zero,
      ne_eq, res_a d hd, res_b d hd, res_c d hd, res_d d hd] <;> omega

theorem emit_silent_excl (x y : Site) (b c : Bool) :
    emit x b y c = .silent ↔ (sdiff x y ≠ 0 ∧ ¬ Excl (sdiff x y) b c) := by
  rw [emit_silent_diff]
  exact diff_silent_iff (sdiff x y) (by unfold sdiff; exact Nat.mod_lt _ (by decide)) b c

#print axioms diff_silent_iff
#print axioms emit_silent_excl
end Short2755.Primary.RootGame.Alias29.Reentry
