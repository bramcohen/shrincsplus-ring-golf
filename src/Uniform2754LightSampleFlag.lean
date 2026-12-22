import Uniform2754LightStageOneSkip
import Uniform2754LightStageOneFlag

/-! UNTESTED. The fast stage one sample vanishes where its `G` slot is one, as `fastSample_big` for rows beyond layer nine:
`state_one_flag` kills the packed value, then the same rounding of zero. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem fastSample_flag_one (s : Setup) (a b k i g F m : Nat) : fastSample s a b k i g F 1 m = 0 := by
  simp only [fastSample, state_one_flag s k i g 0 F 0, Nat.zero_mul]
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(s.q-(k+i+g)) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

#print axioms fastSample_flag_one
end WarmCore.Intake.Light.Stream
