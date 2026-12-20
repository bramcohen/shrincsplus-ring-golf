import Uniform2754ChainWarmProofTraceShadowRoundQ
import Uniform2754ChainWarmProofTraceShadowRoundIter

/-! Stage-by-stage upper rounding of a scalar recurrence (UNTESTED).
`roundIter e a x0 k` applies `x -> upQ e (a * x)` `k` times to `x0`. It dominates the exact
orbit `a^k * x0` (`roundIter_ge`) and exceeds it by at most `2^-e * sum_{i<k} a^i`
(`roundIter_le`, from `iter_bound`).
Consumer: the seven-stage rounded cube-rate recurrence of w7's ShadowClasses / ShadowUpper: the
rounded upper entry never falls below the exact one and the total rounding loss is the explicit
geometric sum. -/

namespace WarmCore.Intake.Shadow

/-- Round up to a multiple of `2^-e` after each multiplication by `a`. -/
def roundIter (e : ℕ) (a x0 : ℚ) : ℕ → ℚ
  | 0 => x0
  | k + 1 => upQ e (a * roundIter e a x0 k)

theorem roundIter_ge (e : ℕ) {a : ℚ} (x0 : ℚ) (ha : 0 ≤ a) (k : ℕ) :
    a ^ k * x0 ≤ roundIter e a x0 k := by
  induction k with
  | zero => simp [roundIter]
  | succ k ih =>
    simp only [roundIter]
    calc a ^ (k + 1) * x0 = a * (a ^ k * x0) := by ring
      _ ≤ a * roundIter e a x0 k := mul_le_mul_of_nonneg_left ih ha
      _ ≤ upQ e (a * roundIter e a x0 k) := upQ_ge e _

theorem roundIter_le (e : ℕ) {a : ℚ} (x0 : ℚ) (ha : 0 ≤ a) (k : ℕ) :
    roundIter e a x0 k ≤ a ^ k * x0 + (1 / 2 ^ e) * ∑ i ∈ Finset.range k, a ^ i :=
  iter_bound (roundIter e a x0) ha (le_refl _)
    (fun i => by
      show upQ e (a * roundIter e a x0 i) ≤ a * roundIter e a x0 i + 1 / 2 ^ e
      exact (upQ_lt e _).le) k

#print axioms roundIter_ge
#print axioms roundIter_le

end WarmCore.Intake.Shadow
