import Uniform2754LightSkipDotFlag

/-! UNTESTED. The concrete stage one guard needs no work at `G = 1`: the packed term is `s.state 1 l i g 0 F 1 0 * _`, zero by
`state_one_flag` and so below `large`, and the dot term is `skipDot_flag_one`, which leaves `2^500 <= large`. `fastGuardSkip_flag_one`
is the whole cell for any `l i g F`; `large_ge_500` is the size fact it uses. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem large_ge_500 : 2^500 ≤ large := by
  unfold large
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem large_pos' : 0 < large := lt_of_lt_of_le (Nat.pos_pow_of_pos 500 (by decide)) large_ge_500

theorem guardCell_flag_one (s : Setup) (a b : Nat) (l i g F : Nat) :
    (decide (s.state 1 l i g 0 F 1 0 * (a + b*1)^(s.q-(l+i+g)) < large) &&
      (decide (9 < l) ||
        decide (skipDot (fastSample s a b) l i g F 1 (bounds (s.stage 1) l) + 2^500 ≤ large))) = true := by
  rw [state_one_flag, skipDot_flag_one, Nat.zero_mul]
  have h1 : decide ((0:Nat) < large) = true := decide_eq_true large_pos'
  have h2 : decide ((0:Nat) + 2^500 ≤ large) = true := decide_eq_true (by rw [Nat.zero_add]; exact large_ge_500)
  rw [h1, h2]
  simp

#print axioms large_ge_500
#print axioms guardCell_flag_one
end WarmCore.Intake.Light.Stream
