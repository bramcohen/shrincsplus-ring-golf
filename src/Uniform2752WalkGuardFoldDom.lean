import Uniform2752WalkGuardDom
import Uniform2754ChainWarmProofTraceShadowFold

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the coefficient bound behind (4).
For an input row `(k,i,g₀,F,G₀)` with `G₀ ≤ g₀`, `b ≤ 4a` and `k+i+g₀ ≤ q`, multiplying the age
polynomial `foldPoly` by the two feed factors `(1+4X)^G₀ (1+2X)^(g₀-G₀)` gives a polynomial whose
degree-`n` coefficient is at most `wsum · a^p · C(q-k-i, n) 4^n`, with `p = q-(k+i+g₀)` and
`wsum` the sum of the weights of the row (`fold_dom`). Each summand is bounded coefficientwise
by `a^(p-c) (1+4X)^(g₀+p)` using `lin_two` and `lin_slope`. -/
namespace WarmCore.Intake.Light
open Polynomial

/-- The total weight of an input row. -/
def wsum (W : Occupancy) (q k i g F G : Nat) : Nat :=
  ∑ c ∈ Finset.range (q-(k+i+g)+1), ∑ C ∈ Finset.range (min c 1+1), W k i g c F G C

theorem term_dom (w : ℕ) (F0 Q R : ℕ[X]) (h : Dom (F0 * Q) R) (n : ℕ) :
    (F0 * (C w * Q)).coeff n ≤ w * R.coeff n := by
  rw [mul_left_comm, coeff_C_mul]
  exact Nat.mul_le_mul_left _ (h n)

theorem fold_dom (W : Occupancy) (q a b k i g0 F G0 n : ℕ) (hG : G0 ≤ g0) (hb : b ≤ 4 * a)
    (hp : k + i + g0 ≤ q) :
    (((1 + 4 * X) ^ G0 * (1 + 2 * X) ^ (g0 - G0)) * foldPoly W q a b k i g0 F G0).coeff n ≤
      wsum W q k i g0 F G0 * (a ^ (q - (k + i + g0)) * ((q - (k + i)).choose n * 4 ^ n)) := by
  unfold foldPoly wsum
  generalize hpdef : q - (k + i + g0) = p
  rw [Finset.mul_sum, finset_sum_coeff, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c hc
  rw [Finset.mul_sum, finset_sum_coeff, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro C hC
  have hc' : c ≤ p := by have := Finset.mem_range.mp hc; omega
  have hC' : C ≤ c := by have := Finset.mem_range.mp hC; omega
  have hq : q - (k + i + g0 + c) = p - c := by omega
  rw [hq]
  have d1 : Dom ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0))
      ((1 + 4 * X) ^ G0 * (1 + 4 * X) ^ (g0 - G0)) :=
    Dom.mul (Dom.pow (Dom.refl _) G0) (Dom.pow lin_two (g0 - G0))
  have d2 : Dom ((1 + 4 * X : ℕ[X]) ^ C * ((1 + 2 * X) ^ (c - C) * (Polynomial.C a + Polynomial.C b * X) ^ (p - c)))
      ((1 + 4 * X) ^ C * ((1 + 4 * X) ^ (c - C) * (Polynomial.C a * (1 + 4 * X)) ^ (p - c))) :=
    Dom.mul (Dom.refl _) (Dom.mul (Dom.pow lin_two _) (Dom.pow (lin_slope a b hb) _))
  have e : ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 4 * X) ^ (g0 - G0)) *
      ((1 + 4 * X) ^ C * ((1 + 4 * X) ^ (c - C) * (Polynomial.C a * (1 + 4 * X)) ^ (p - c))) =
      Polynomial.C (a ^ (p - c)) * (1 + 4 * X) ^ (g0 + p) := by
    have h1 : g0 + p = (G0 + (g0 - G0)) + (C + ((c - C) + (p - c))) := by omega
    rw [map_pow, mul_pow, h1]
    ring
  have dom : Dom (((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0)) *
      ((1 + 4 * X) ^ C * ((1 + 2 * X) ^ (c - C) * (Polynomial.C a + Polynomial.C b * X) ^ (p - c))))
      (Polynomial.C (a ^ (p - c)) * (1 + 4 * X) ^ (g0 + p)) := by
    rw [← e]
    exact Dom.mul d1 d2
  refine Nat.le_trans (term_dom _ _ _ _ dom n) ?_
  rw [coeff_C_mul, coeff_four_pow]
  have hE : g0 + p = q - (k + i) := by omega
  have ha : a ^ c * a ^ (p - c) = a ^ p := by
    rw [← pow_add]
    congr 1
    omega
  rw [hE]
  refine Nat.le_of_eq ?_
  rw [← ha]
  ring

#print axioms term_dom
#print axioms fold_dom
end WarmCore.Intake.Light
