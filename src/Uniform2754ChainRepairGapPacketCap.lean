import Uniform2754SmallWide

/-! Carry bound for a sum of weighted trail polynomials. Each step increases
length by one and a selected step contributes an additional stride. -/
namespace Uniform2754.Packet
open Polynomial
noncomputable section
set_option maxHeartbeats 3000000

def edge (S w : ℕ) (q : ℕ[X]) : ℕ[X] := (q + q * C w * X^S) * X

def Safe (S M c : ℕ) (p : ℕ[X]) :=
  ∀ (i d : ℕ), i < (d+1)*S → p.coeff i ≤ c*(1+i*M)^d

variable {S M c b w : ℕ} {p q : ℕ[X]}

theorem safe_zero : Safe S M 0 0 := by simp [Safe]

theorem safe_one : Safe S M 1 1 := by
  intro i d _
  cases i <;> simp [coeff_one]

theorem Safe.add (a : Safe S M c p) (e : Safe S M b q) :
    Safe S M (c+b) (p+q) := by
  intro i d h
  rw [coeff_add,add_mul]
  exact Nat.add_le_add (a i d h) (e i d h)

theorem power_step (z M d : ℕ) :
    z^(d+1)+z^d*M ≤ (z+M)^(d+1) := by
  rw [pow_succ,← mul_add,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

theorem Safe.edge (a : Safe S M b q) (hw : w ≤ M) :
    Safe S M b (edge S w q) := by
  intro i d h
  cases i with
  | zero => simp [Packet.edge]
  | succ i =>
    rw [Packet.edge,coeff_mul_X,coeff_add,coeff_mul_X_pow']
    have first := a i d (by omega)
    rw [Nat.succ_mul,← add_assoc]
    split
    · rename_i hi
      rw [coeff_mul_C]
      cases d with
      | zero => simp at h; omega
      | succ d =>
        rw [Nat.succ_mul (d+1)] at h
        have second := a (i-S) d (by omega)
        have le : q.coeff (i-S) ≤ b*(1+i*M)^d :=
          second.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le i S)) _) _))
        refine le_trans (Nat.add_le_add first (Nat.mul_le_mul le hw)) ?_
        rw [mul_assoc,← mul_add]
        exact Nat.mul_le_mul_left _ (power_step _ _ _)
    · rw [add_zero]
      exact first.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))

theorem Safe.bound {n D R : ℕ} (a : Safe S M c p)
    (fits : c*(1+(D+1)*S*M)^D < R) (h : n < (D+1)*S) : p.coeff n < R :=
  lt_of_le_of_lt ((a n D h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right M h.le) _) D))) fits

#print axioms Safe.edge
#print axioms Safe.bound
end
end Uniform2754.Packet
