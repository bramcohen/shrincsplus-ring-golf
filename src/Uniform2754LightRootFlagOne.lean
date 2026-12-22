import Uniform2754LightRootClip

/-! UNTESTED. A forced default of the root price columns. The digit table has `digits l true = 0` for every `l`, so
`digit l j 1 = 0` (`digit_flag_one`); the closed start then vanishes for `F = 1` (`start_flag_one`), hence the root state
(`root_flag_one`) and every root price term with `F = 1` (`rootTerm_flag_one`). A consumer need not run the `F = 1` rows of
the root checks. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

theorem digits_true (l : Nat) : digits l true = 0 := by
  unfold digits
  split <;> first | rfl | (simp at *)

theorem digit_flag_one (l j : Nat) : digit l j 1 = 0 := by
  unfold digit
  simp [digits_true, Bits.part]

theorem start_flag_one (u q early late k i g c G C : Nat) :
    Flow.start digit u q early late k i g c 1 G C = 0 := by
  unfold Flow.start
  by_cases h : (g != 0 || c != 0 || G != 0 || C != 0 || k+i == 0) = true
  · rw [if_pos h]
  · rw [if_neg h]
    simp only [digit_flag_one, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    generalize u^q*2^500 = d
    by_cases hd : d = 0
    · subst hd
      simp
    · have : (d-1)/d = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]

theorem root_flag_one (s : Setup) (k i g c G C : Nat) : s.state 0 k i g c 1 G C = 0 :=
  start_flag_one s.u s.q s.early s.late k i g c G C

#print axioms digit_flag_one
#print axioms start_flag_one
#print axioms root_flag_one
end WarmCore.Intake.Light
