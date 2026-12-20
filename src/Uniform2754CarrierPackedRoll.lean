import Uniform2754CarrierGuardBits

/-! Read an entire y polynomial from a convolution in x. A reversed
weight table puts the contracted row at the chosen index N. -/
namespace Uniform2754.CarrierPacked
open Polynomial Finset IncompleteKronecker
noncomputable section

theorem row (P : Bi) (B L N : ℕ) (outer : atXY P 1 B < B^L) :
    atXY P (B^L) B / (B^L)^N % (B^L) = (P.coeff N).eval B := by
  unfold atXY
  rw [kron_decode _ _ outer,line_coeff]

def reversed (N : ℕ) (w : ℕ → Polynomial ℕ) : Bi :=
  ∑ t ∈ range (N+1), C (w t) * X^(N-t)

def roll (N : ℕ) (P : Bi) (w : ℕ → Polynomial ℕ) :=
  ∑ t ∈ range (N+1), P.coeff t * w t

theorem convolution (N : ℕ) (P : Bi) (w : ℕ → Polynomial ℕ) :
    (P * reversed N w).coeff N = roll N P w := by
  unfold reversed roll
  rw [mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  rw [← mul_assoc,coeff_mul_X_pow',if_pos (by omega),show N-(N-t)=t by omega,coeff_mul_C]

theorem atXY_mul (P Q : Bi) (x y : ℕ) :
    atXY (P*Q) x y = atXY P x y * atXY Q x y := by
  simp [atXY,line]

def extract (B L N p q : ℕ) := p*q / (B^L)^N % (B^L)

theorem rolled (N : ℕ) (P : Bi) (w : ℕ → Polynomial ℕ) (B L : ℕ)
    (outer : atXY P 1 B * atXY (reversed N w) 1 B < B^L) :
    extract B L N (atXY P (B^L) B) (atXY (reversed N w) (B^L) B) =
    (roll N P w).eval B := by
  rw [← atXY_mul] at outer
  rw [extract,← atXY_mul,row _ _ _ _ outer,convolution]

theorem check_row {P Q : Polynomial ℕ} {b n : ℕ}
    (hp : P.eval 1 < base b) (hq : Q.eval 1 < base b)
    (ok : check b n (P.eval (base b)) (Q.eval (base b)) = true)
    (j : ℕ) (hj : j < n) : P.coeff j ≤ Q.coeff j := by
  rw [check,mask_eq] at ok
  rw [← kron_decode _ _ hp j,← kron_decode _ _ hq j]
  exact accepted ok _ hj

/-- The functions p and q are arithmetic evaluators for the moment and
reversed menu polynomials. The same evaluations at one control carries. -/
def validate (b L N n : ℕ) (p q : ℕ → ℕ → ℕ) (cap : ℕ → ℕ) : Bool :=
  let B := base b
  decide (p 1 1 * q 1 1 < B) &&
  decide (cap 1 < B) &&
  decide (p 1 B * q 1 B < B^L) &&
  check b n (extract B L N (p (B^L) B) (q (B^L) B)) (cap B)

theorem validate_sound {b L N n : ℕ} {P : Bi} {w : ℕ → Polynomial ℕ} {Q : Polynomial ℕ}
    (ok : validate b L N n (atXY P) (atXY (reversed N w)) (fun x => Q.eval x) = true)
    (j : ℕ) (hj : j < n) : (roll N P w).coeff j ≤ Q.coeff j := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2
  rw [rolled _ _ _ _ _ ok.1.2] at h
  apply check_row _ ok.1.1.2 h j hj
  have g := ok.1.1.1
  rw [← atXY_mul] at g
  rw [← convolution,← line_coeff]
  exact lt_of_le_of_lt (coeff_le_eval_one _ _) g

#print axioms validate_sound
end
end Uniform2754.CarrierPacked
