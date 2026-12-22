import Uniform2754ChainLateProofDpDirectKernel
import Alias29ContactsPairKernelDotEq

namespace Uniform2754.DirectKernel
open Finset Alias29.Radix Alias29.PairLite Alias29.FastRows

/-- Pack each column with the early split as the inner index. The output
digit at position n-1 then contains the whole vector of m products. -/
def product (s m n : ℕ) (f : Matrix) (x : ℕ → ℕ) : ℕ :=
  let v := backward (s*m) x n
  let a := forward (s*m) (fun j => backward s (fun e => f e j) m) n
  slice (s*m) (n-1) (v*a)

theorem product_eq {s m n : ℕ} {f : Matrix} {x : ℕ → ℕ}
    (hn : 0 < n) (small : sumRows m n f * acc x n < 2^s) :
    product s m n f x =
      encode (2^s) m (fun e => ∑ j ∈ range n, f e j * x j) := by
  have bound (e : ℕ) (he : e < m) :
      (∑ i : Fin n, ∑ j : Fin n, x i.val * f e j.val) < 2^s := by
    have part : (∑ j ∈ range n, f e j) ≤ sumRows m n f := by
      simp only [sumRows, seriesAcc]
      exact single_le_sum (f := fun i => ∑ j ∈ range n, f i j)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr he)
    simp only [← mul_sum, ← sum_mul, Fin.sum_univ_eq_sum_range]
    rw [mul_comm, ← seriesAcc n x]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ part) small
  have h := matrix s m (fun i : Fin n => x i.val) (fun j e => f e j.val) hn bound
  unfold vector columns at h
  unfold product
  simp only [leftAcc, rightAcc]
  have col (j : ℕ) : (∑ e ∈ range m, f e j * (2^s)^e) = encode (2^s) m (fun e => f e j) := rfl
  simp only [col, ← Fin.sum_univ_eq_sum_range]
  rw [h]
  unfold encode
  exact sum_congr rfl fun e _ => congrArg (· * (2^s)^e)
    (sum_congr rfl fun j _ => Nat.mul_comm _ _)

theorem product_digit {s m n : ℕ} {f : Matrix} {x : ℕ → ℕ}
    (hn : 0 < n) (small : sumRows m n f * acc x n < 2^s)
    (e : ℕ) (he : e < m) :
    slice s e (product s m n f x) = ∑ j ∈ range n, f e j * x j := by
  rw [product_eq hn small, slice_eq]
  refine extract _ (by positivity) _ _ ?_ _ he
  intro d hd
  refine lt_of_le_of_lt ?_ small
  have part : (∑ j ∈ range n, f d j) ≤ sumRows m n f := by
    simp only [sumRows, seriesAcc]
    exact single_le_sum (f := fun i => ∑ j ∈ range n, f i j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
  refine le_trans ?_ (Nat.mul_le_mul_right _ part)
  rw [sum_mul, seriesAcc]
  exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (single_le_sum
    (f := x) (fun _ _ => Nat.zero_le _) hj)

#print axioms product_digit
end Uniform2754.DirectKernel
