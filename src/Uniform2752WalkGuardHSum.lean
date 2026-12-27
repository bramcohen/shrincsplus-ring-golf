import Uniform2752WalkGuardFeed

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: one input row against all its
output rows. For a fixed input `(k,i,g₀,F,G₀)`, the feed multipliers over all `(t,h)`, `h ≤ min t 1`,
`t ≤ n`, times the age coefficient of degree `n-t`, sum to at most the degree-`n` coefficient of
`(1+4X)^G₀ (1+2X)^(g₀-G₀) · foldPoly`, hence (by `fold_dom`) to at most
`wsum · a^p · C(q-k-i, n) 4^n` (`hsum_le`). The step `mult_sum_le` extends the sum over `h` to the
full degree-`t` coefficient of the two feed factors. -/
namespace WarmCore.Intake.Light
open Polynomial Token

theorem mult_sum_le (G0 g0 t : Nat) :
    accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
        (min t 1 + 1) ≤
      ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0)).coeff t := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, acc_eq]
  have hsub : Finset.range (min t 1 + 1) ⊆ Finset.range (t + 1) :=
    fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  refine Nat.le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  apply Nat.le_of_eq
  apply Finset.sum_congr rfl
  intro h _
  simp only [coeff_four_pow, coeff_two_pow, comb_eq]

theorem hsum_le (W : Occupancy) (q a b k i g0 F G0 n : Nat) (hG : G0 ≤ g0) (hb : b ≤ 4 * a)
    (hp : k + i + g0 ≤ q) :
    ∑ t ∈ Finset.range (n + 1),
        accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)))
          (min t 1 + 1) * (foldPoly W q a b k i g0 F G0).coeff (n - t) ≤
      wsum W q k i g0 F G0 * (a ^ (q - (k + i + g0)) * ((q - (k + i)).choose n * 4 ^ n)) := by
  refine Nat.le_trans ?_ (fold_dom W q a b k i g0 F G0 n hG hb hp)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_le_sum (fun t _ => Nat.mul_le_mul_right _ (mult_sum_le G0 g0 t))

#print axioms mult_sum_le
#print axioms hsum_le
end WarmCore.Intake.Light
