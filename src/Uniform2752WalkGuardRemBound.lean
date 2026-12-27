import Uniform2752WalkGuardInputSum
import Uniform2752WalkGuardRowEnough

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.3 of the note Uniform2754WorkerThreeWalkGuard: the rounding remainder of one input row,
one feed multiplier times one packet bound per sample ceiling. For `G₀ ≤ 1`, `g₀ ≤ 28`, `t ≤ 9`
the multipliers at one step sum to at most `2^51` (`mulSum_le`); with each packet bound at most
`P = 2^500` (`cube_term_one`) the remainder of `input_sum_le` is at most `2^58 · P` per row
(`rem_le`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem mulSum_le (G0 g0 t : Nat) (hG : G0 ≤ 1) (hg : g0 ≤ 28) (ht : t ≤ 9) :
    mulSum G0 g0 t ≤ 2 ^ 51 := by
  have term : ∀ h, h < min t 1 + 1 →
      comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h)) ≤ 2 ^ 50 := by
    intro h hh
    have c1 : comb G0 h ≤ 2 := by
      rw [comb_eq]
      exact Nat.le_trans (choose_le_two_pow' _ _)
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) hG) (by decide))
    have c2 : 4 ^ h ≤ 4 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : h ≤ 1)) (by decide)
    have c3 : comb (g0 - G0) (t - h) ≤ 2 ^ 28 := by
      rw [comb_eq]
      exact Nat.le_trans (choose_le_two_pow' _ _) (Nat.pow_le_pow_right (by omega) (by omega))
    have c4 : 2 ^ (t - h) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    calc comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h))
        ≤ 2 * 4 * (2 ^ 28 * 2 ^ 9) :=
          Nat.mul_le_mul (Nat.mul_le_mul c1 c2) (Nat.mul_le_mul c3 c4)
      _ ≤ 2 ^ 50 := by decide
  have h1 := acc_le_const _ (2 ^ 50) (min t 1 + 1) term
  unfold mulSum
  refine Nat.le_trans h1 ?_
  calc (min t 1 + 1) * 2 ^ 50 ≤ 2 * 2 ^ 50 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 51 := by decide

theorem rem_le (A : WarmCore.Cube) (q k g0 G0 : Nat) (hk : k ≤ 9) (hq : q ≤ 28) (hG : G0 ≤ 1)
    (hg : g0 ≤ 28) (hcube : CubeAt A k) :
    ∑ n ∈ range (min (9 - k) (q - k) + 1), ∑ t ∈ range (n + 1),
        mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) ≤ 2 ^ 58 * 2 ^ 500 := by
  have inner : ∀ n, n < min (9 - k) (q - k) + 1 → ∀ t, t < n + 1 →
      mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) ≤ 2 ^ 51 * 2 ^ 500 := by
    intro n hn t ht
    exact Nat.mul_le_mul (mulSum_le G0 g0 t hG hg (by omega))
      (cube_term_one A k n t (by omega) (by omega) (by omega) hcube)
  simp only [← acc_eq]
  have h1 := acc_le_const (fun n => accumulate (fun t =>
      mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n)) (n + 1))
    (10 * (2 ^ 51 * 2 ^ 500)) (min (9 - k) (q - k) + 1) (by
      intro n hn
      have := acc_le_const (fun t => mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n))
        (2 ^ 51 * 2 ^ 500) (n + 1) (fun t ht => inner n hn t ht)
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (by omega)))
  refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : min (9 - k) (q - k) + 1 ≤ 10)) ?_)
  generalize (2 : Nat) ^ 500 = P
  have h : 10 * (10 * 2 ^ 51) ≤ 2 ^ 58 := by decide
  calc 10 * (10 * (2 ^ 51 * P)) = 10 * (10 * 2 ^ 51) * P := by ring
    _ ≤ 2 ^ 58 * P := Nat.mul_le_mul_right _ h

#print axioms mulSum_le
#print axioms rem_le
end WarmCore.Intake.Light
