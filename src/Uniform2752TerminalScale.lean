import Uniform2752TerminalPoly

/-! Separate the common integer rate scale from both arrival indices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Factors := List (ℕ × ℕ)

noncomputable def weighted (q d : ℕ) : Factors → Polynomial ℕ
  | [] => 1
  | f :: fs => twoRates q (f.1*d) (f.2*d) * weighted q d fs

def triangle : Factors → ℕ → ℕ → ℕ
  | [], e, l => if e+l = 0 then 1 else 0
  | f :: fs, e, l => triangle fs e l +
      (if e = 0 then 0 else f.1 * triangle fs (e-1) l) +
      (if l = 0 then 0 else f.2 * triangle fs e (l-1))

theorem triangle_zero (fs : Factors) (e l : ℕ) (h : fs.length < e+l) :
    triangle fs e l = 0 := by
  induction fs generalizing e l with
  | nil => rw [triangle, if_neg (by omega)]
  | cons f fs ih =>
    simp only [List.length_cons] at h
    rw [triangle, ih e l (by omega), ih (e-1) l (by omega), ih e (l-1) (by omega)]
    simp

theorem weighted_step (q d : ℕ) (f : ℕ × ℕ) (fs : Factors) (j : ℕ) :
    (weighted q d (f :: fs)).coeff j =
      (weighted q d fs).coeff j +
      f.1*d*(if 1 ≤ j then (weighted q d fs).coeff (j-1) else 0) +
      f.2*d*(if q+1 ≤ j then (weighted q d fs).coeff (j-(q+1)) else 0) := by
  have eq (P : Polynomial ℕ) (a b : ℕ) :
      twoRates q a b * P =
        P + C a * (P * Polynomial.X^1) + C b * (P * Polynomial.X^(q+1)) := by
    unfold twoRates
    ring
  rw [weighted, eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_mul_X_pow', coeff_mul_X_pow']

theorem weighted_coeff (q d : ℕ) (fs : Factors) (fit : fs.length ≤ q)
    (e l : ℕ) (he : e ≤ q) :
    (weighted q d fs).coeff (e+(q+1)*l) = d^(e+l) * triangle fs e l := by
  revert fit e l
  induction fs with
  | nil =>
    intro fit e l he
    by_cases h : e+l = 0
    · have he0 : e = 0 := by omega
      have hl0 : l = 0 := by omega
      subst e
      subst l
      simp [weighted, triangle]
    · have ne : e+(q+1)*l ≠ 0 := by rw [Nat.succ_mul]; omega
      simp [weighted, triangle, coeff_one, ne, Ne.symm ne, h]
  | cons f fs ih =>
    intro fit e l he
    simp only [List.length_cons] at fit
    have tail := ih (show fs.length ≤ q by omega)
    have early :
        f.1*d*(if 1 ≤ e+(q+1)*l then (weighted q d fs).coeff (e+(q+1)*l-1) else 0) =
          d^(e+l) * (if e = 0 then 0 else f.1 * triangle fs (e-1) l) := by
      cases e with
      | zero =>
        cases l with
        | zero => simp
        | succ l =>
          rw [show 0+(q+1)*(l+1)-1 = q+(q+1)*l by rw [Nat.mul_succ]; omega,
            tail q l le_rfl, triangle_zero fs q l (by omega)]
          simp
      | succ e =>
        rw [if_pos (by omega), if_neg (by omega), Nat.succ_sub_one,
          show e+1+(q+1)*l-1 = e+(q+1)*l by omega, tail e l (by omega),
          show e+1+l = e+l+1 by omega, pow_succ]
        ring
    have late :
        f.2*d*(if q+1 ≤ e+(q+1)*l then (weighted q d fs).coeff (e+(q+1)*l-(q+1)) else 0) =
          d^(e+l) * (if l = 0 then 0 else f.2 * triangle fs e (l-1)) := by
      cases l with
      | zero => simp [show ¬ q+1 ≤ e by omega]
      | succ l =>
        have h : q+1 ≤ e+(q+1)*(l+1) := by rw [Nat.mul_succ]; omega
        rw [if_pos h, if_neg (by omega), Nat.succ_sub_one,
          show e+(q+1)*(l+1)-(q+1) = e+(q+1)*l by rw [Nat.mul_succ]; omega,
          tail e l he, show e+(l+1) = e+l+1 by omega, pow_succ]
        ring
    rw [weighted_step, tail e l he, early, late]
    simp only [triangle]
    ring

#print axioms triangle_zero
#print axioms weighted_step
#print axioms weighted_coeff

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
