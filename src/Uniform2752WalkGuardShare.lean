import Uniform2752WalkGuardFeed
import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: the sum of `share m h y` over
`h + y = n` is the degree-`n` coefficient of `(1+4X)^r (1+2X)^(m-r)` with `r = min m 2`
(`share_coeff`), hence at most `C(m,n) 4^n` (`share_sum_le`). -/
namespace WarmCore.Intake.Light
open Polynomial

theorem chooseN_eq (n k : Nat) : chooseN n k = n.choose k := by
  induction k with
  | zero => simp [chooseN]
  | succ k ih =>
    rw [chooseN, ih]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

theorem share_coeff (m n : Nat) :
    ∑ h ∈ Finset.range (n + 1), share m h (n - h) =
      ((1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 2 * X) ^ (m - min m 2)).coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro h _
  simp only [share, coeff_four_pow, coeff_two_pow, chooseN_eq]

theorem share_sum_le (m n : Nat) :
    ∑ h ∈ Finset.range (n + 1), share m h (n - h) ≤ m.choose n * 4 ^ n := by
  rw [share_coeff]
  have d : Dom ((1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 2 * X) ^ (m - min m 2))
      ((1 + 4 * X : ℕ[X]) ^ m) := by
    have e : (1 + 4 * X : ℕ[X]) ^ m =
        (1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 4 * X) ^ (m - min m 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    exact (Dom.refl _).mul (lin_two.pow _)
  exact Nat.le_trans (d n) (Nat.le_of_eq (coeff_four_pow m n))

#print axioms chooseN_eq
#print axioms share_coeff
#print axioms share_sum_le
end WarmCore.Intake.Light
