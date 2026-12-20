import Uniform2754ChainWarmProofTraceShadowSample
import Uniform2754ChainWarmProofTraceShadowRound

/-! The sample digit is the ceiling of the formal coefficient over the age denominator (UNTESTED).
Under the carry-free hypothesis `h1` (as in `ShadowSample.sample_mono`; `guards` / `ShadowDigits`
provide it), `Flow.sample W q a b k i g F G m` is the ceiling of
`(foldPoly ...).coeff m / a^(q-(k+i+g))`: `sample_ge` says it is at least the exact quotient and
`sample_le` that it exceeds it by at most `1`.
Consumer: the `ceilSample` field of w7's `RoundedTrace` (ShadowRound): `sample n i <= eval + 1`
and the exact lower side used with `ageGap`. -/

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake

theorem sample_ge (W : Occupancy) (q a b k i g F G m : Nat) (ha : 0 < a)
    (h1 : WarmCore.Bits.part 1024 (Flow.aged W q a b k i g F G) m
      = (foldPoly W q a b k i g F G).coeff m) :
    ((foldPoly W q a b k i g F G).coeff m : ℚ) / ((a ^ (q - (k + i + g)) : ℕ) : ℚ)
      ≤ (Flow.sample W q a b k i g F G m : ℚ) := by
  have hd : 0 < a ^ (q - (k + i + g)) := Nat.pos_pow_of_pos _ ha
  unfold Flow.sample
  dsimp only
  rw [h1]
  generalize (foldPoly W q a b k i g F G).coeff m = c
  generalize a ^ (q - (k + i + g)) = d at hd ⊢
  have h := Nat.div_add_mod (c + (d - 1)) d
  have hr := Nat.mod_lt (c + (d - 1)) hd
  have hc : c ≤ (c + (d - 1)) / d * d := by
    rw [Nat.mul_comm ((c + (d - 1)) / d) d]
    generalize d * ((c + (d - 1)) / d) = y at h ⊢
    generalize (c + (d - 1)) % d = r at h hr
    omega
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d)]
  exact_mod_cast hc

theorem sample_le (W : Occupancy) (q a b k i g F G m : Nat) (ha : 0 < a)
    (h1 : WarmCore.Bits.part 1024 (Flow.aged W q a b k i g F G) m
      = (foldPoly W q a b k i g F G).coeff m) :
    (Flow.sample W q a b k i g F G m : ℚ)
      ≤ ((foldPoly W q a b k i g F G).coeff m : ℚ) / ((a ^ (q - (k + i + g)) : ℕ) : ℚ) + 1 := by
  have hd : 0 < a ^ (q - (k + i + g)) := Nat.pos_pow_of_pos _ ha
  unfold Flow.sample
  dsimp only
  rw [h1]
  exact WarmCore.Intake.Shadow.ceil_div_upper _ _ hd

#print axioms sample_ge
#print axioms sample_le

end WarmCore.Intake.Light
