import Uniform2752WalkGuardSums
import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: rounding up the old entries. For a
total `x`, `up x 2^500 1 = ⌈x / 2^500⌉`, so `2^500 · up x 2^500 1 ≤ x + 2^500` (`up_mul_le`);
over `n` columns the extra is `n · 2^500` (`up_sum_le`). The constants of the step bound add up to
less than `2^80` for `q ≤ 28` (`step_const`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem up_mul_le (x : Nat) : 2 ^ 500 * up x (2 ^ 500) 1 ≤ x + 2 ^ 500 := by
  unfold up
  have h := Nat.mul_div_le (x * 1 + (2 ^ 500 - 1)) (2 ^ 500)
  have hp : 0 < 2 ^ 500 := Nat.two_pow_pos _
  omega

theorem up_sum_le (n : Nat) (f : Nat → Nat) :
    2 ^ 500 * ∑ k ∈ range n, up (f k) (2 ^ 500) 1 ≤ ∑ k ∈ range n, f k + n * 2 ^ 500 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add]
    have h := up_mul_le (f n)
    have e : (n + 1) * 2 ^ 500 = n * 2 ^ 500 + 2 ^ 500 := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem step_const (q : Nat) (hq : q ≤ 28) :
    2 ^ 17 * 20 + 2 ^ 17 * 2 ^ 58 + 2 * (q + 1) ≤ 2 ^ 80 := by
  have h1 : 2 ^ 17 * 2 ^ 58 = 2 ^ 75 := by rw [← Nat.pow_add]
  have h2 : 2 ^ 17 * 20 + 2 ^ 75 + 2 * 29 ≤ 2 ^ 80 := by norm_num
  omega

theorem mass_arith (L R Pr Sp U O D T H Spj q P : Nat) (hP : 0 < P)
    (hlr : (L + R) * P ≤ D + 2 ^ 17 * 20 * P) (hol : D ≤ T + 2 ^ 17 * (2 ^ 58 * P))
    (hup : P * Pr ≤ Spj + (q + 1) * P) (hpt : Spj ≤ O * P)
    (hsp : P * Sp ≤ H + (q + 1) * P) (hTH : T + H ≤ U * P)
    (hc : (2 ^ 17 * 20 + 2 ^ 17 * 2 ^ 58 + 2 * (q + 1)) * P ≤ 2 ^ 80 * P) :
    L + (R + (Pr + Sp)) ≤ U + O + 2 ^ 80 := by
  have e : (2 ^ 17 * 20 + 2 ^ 17 * 2 ^ 58 + 2 * (q + 1)) * P =
      2 ^ 17 * 20 * P + 2 ^ 17 * (2 ^ 58 * P) + 2 * ((q + 1) * P) := by ring
  have e1 : (L + (R + (Pr + Sp))) * P = (L + R) * P + Pr * P + Sp * P := by ring
  have e2 : (U + O + 2 ^ 80) * P = U * P + O * P + 2 ^ 80 * P := by ring
  have e3 : P * Pr = Pr * P := Nat.mul_comm _ _
  have e4 : P * Sp = Sp * P := Nat.mul_comm _ _
  refine Nat.le_of_mul_le_mul_right ?_ hP
  omega

#print axioms up_sum_le
#print axioms mass_arith
#print axioms step_const
end WarmCore.Intake.Light
