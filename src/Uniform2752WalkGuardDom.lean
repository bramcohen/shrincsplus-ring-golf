import Uniform2754ChainWarmProofTraceShadowFold

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: coefficientwise domination in `ℕ[X]`.
`Dom p r` says every coefficient of `p` is at most the one of `r`; it is preserved by sums,
products, powers and scalar multiples. `lin_two` and `lin_slope` compare the linear factors
`1+2X` and `a+bX` (with `b ≤ 4a`) with `1+4X` and `a(1+4X)`, and `coeff_linpow_nat` gives the
coefficient `C(N,n) s^n` of `(1+sX)^N`. -/
namespace WarmCore.Intake.Light
open Polynomial

def Dom (p r : ℕ[X]) : Prop := ∀ n, p.coeff n ≤ r.coeff n

theorem Dom.refl (p : ℕ[X]) : Dom p p := fun _ => Nat.le_refl _

theorem Dom.trans {p r s : ℕ[X]} (h : Dom p r) (h' : Dom r s) : Dom p s :=
  fun n => Nat.le_trans (h n) (h' n)

theorem Dom.add_right (p s : ℕ[X]) : Dom p (p + s) := by
  intro n
  rw [coeff_add]
  exact Nat.le_add_right _ _

theorem Dom.mul {p p' r r' : ℕ[X]} (h : Dom p p') (h' : Dom r r') : Dom (p * r) (p' * r') := by
  intro n
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h _) (h' _)

theorem Dom.pow {p r : ℕ[X]} (h : Dom p r) (N : ℕ) : Dom (p ^ N) (r ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact Dom.refl _
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Dom.C_mul {p r : ℕ[X]} (c : ℕ) (h : Dom p r) : Dom (C c * p) (C c * r) := by
  intro n
  rw [coeff_C_mul, coeff_C_mul]
  exact Nat.mul_le_mul_left _ (h n)

theorem coeff_linpow_nat (s N : ℕ) : ∀ n, ((1 + C s * X) ^ N).coeff n = N.choose n * s ^ n := by
  induction N with
  | zero =>
    intro n
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_one]
  | succ N ih =>
    intro n
    have e : (1 + C s * X) ^ (N+1) =
        (1 + C s * X) ^ N + ((1 + C s * X) ^ N * C s) * X := by
      rw [pow_succ]; ring
    cases n with
    | zero =>
      rw [e, coeff_add, coeff_mul_X_zero, ih]
      simp
    | succ n =>
      rw [e, coeff_add, coeff_mul_X, coeff_mul_C, ih, ih, Nat.choose_succ_succ]
      ring

theorem four_eq : (1 + 4 * X : ℕ[X]) = 1 + C 4 * X := by simp

theorem coeff_four_pow (N n : ℕ) : ((1 + 4 * X : ℕ[X]) ^ N).coeff n = N.choose n * 4 ^ n := by
  rw [four_eq]
  exact coeff_linpow_nat 4 N n

theorem lin_two : Dom (1 + 2 * X : ℕ[X]) (1 + 4 * X) := by
  have e : (1 + 4 * X : ℕ[X]) = (1 + 2 * X) + 2 * X := by ring
  rw [e]
  exact Dom.add_right _ _

theorem lin_slope (a b : ℕ) (hb : b ≤ 4 * a) :
    Dom (C a + C b * X : ℕ[X]) (C a * (1 + 4 * X)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
  have e : (C a * (1 + 4 * X) : ℕ[X]) = (C a + C b * X) + C d * X := by
    have h4 : (C (4 * a) : ℕ[X]) = 4 * C a := by simp
    have h5 : (C a * (1 + 4 * X) : ℕ[X]) = C a + C (4 * a) * X := by rw [h4]; ring
    rw [h5, hd, map_add]
    ring
  rw [e]
  exact Dom.add_right _ _

#print axioms coeff_linpow_nat
#print axioms coeff_four_pow
#print axioms lin_two
#print axioms lin_slope
end WarmCore.Intake.Light
