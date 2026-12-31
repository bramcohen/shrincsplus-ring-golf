import Uniform2754ChainRimPack

/-! SourceLean2752.md, A single choice of powers in a histogram packet. -/
namespace Uniform2754.ChainRimPack
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Row.slice (a : Row) (k l t : ℕ) :=
  a.left.digits^k * a.mid.digits^l * a.right.digits^t

theorem slice_bound (a : Row) (ha : a.size ≤ 620000) (k l t : ℕ) :
    (a.left.poly^k * a.mid.poly^l * a.right.poly^t).eval 1 ≤ 620000^(k+l+t) := by
  simp only [eval_mul, eval_pow, Linear.poly, eval_add, eval_C, eval_X, mul_one, pow_add]
  unfold Row.size at ha
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k)
    (Nat.pow_le_pow_left (by omega) l)) (Nat.pow_le_pow_left (by omega) t)

theorem slice_eq {A : Type} [Fintype A] (r : A → Row) (w : A → ℕ)
    {q j k l t : ℕ} (fit : ∀ i, (r i).size ≤ 620000)
    (pop : (∑ i, w i) ≤ 2025) (hq : q ≤ 28) (h : k+l+t=q) (hj : j ≤ q) :
    Small.Packed.limb scale (∑ i, w i * (r i).slice k l t) j *
        (q.choose t * (q-t).choose l) =
      Small.Packed.limb scale (∑ i, w i * (r i).number q) (j+cell q l t) := by
  let P := ∑ i, C (w i) * ((r i).left.poly^k * (r i).mid.poly^l * (r i).right.poly^t)
  have bound : P.eval 1 < scale := by
    simp only [P, eval_finsetSum, eval_mul, eval_C]
    apply lt_of_le_of_lt (sum_le_sum (g := fun i => w i * 620000^28) ?_)
    · rw [← sum_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ pop) (by unfold scale; decide +kernel)
    intro i _
    apply Nat.mul_le_mul_left
    have hb := slice_bound (r i) (fit i) k l t
    rw [h] at hb
    simp only [eval_mul] at hb
    exact hb.trans (Nat.pow_le_pow_right (by decide) hq)
  have e := Small.Packed.polynomial_limb P scale bound j
  simp only [P, eval_finsetSum, eval_mul, eval_pow, eval_C, Linear.digits_eq,
    finsetSum_coeff, coeff_C_mul] at e
  rw [batch r w fit pop hq h hj]
  exact congrArg (fun n => n * (q.choose t * (q-t).choose l)) e

#print axioms slice_bound
#print axioms slice_eq
end Uniform2754.ChainRimPack
