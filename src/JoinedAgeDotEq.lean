import JoinedAgeDot
import Alias29ContactsPairMatrix

namespace JoinedAge
open Finset
open Alias29.PairedMatrix

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, ih, sum_range_succ]

theorem readDot_eq (bits size : ℕ) (a b : ℕ → ℕ)
    (fit : sumN a size * sumN b size < 2^bits) :
    readDot bits size (pack bits size a) (reversePack bits size b) =
      sumN (fun j => a j * b j) size := by
  let A : Fin 1 → Fin size → ℕ := fun _ j => a j.val
  let B : Fin size → ℕ := fun j => b j.val
  have h : (∑ i, ∑ j, A i j) * (∑ j, B j) < 2^bits := by
    simpa only [A, B, Fin.sum_univ_one, Fin.sum_univ_eq_sum_range, sumN_eq] using fit
  have r := gemv_eq (2^bits) A B h 0
  simp only [gemv, field, left, right, Fin.sum_univ_one, A, B, Fin.val_zero,
    mul_zero, zero_add] at r
  simpa only [readDot, pack, reversePack, sumN_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    pow_mul, ← Fin.sum_univ_eq_sum_range] using r

/-- Any number of early/late splits can share one continuation. The size
    bound suffices for every coefficient of the integer product. -/
theorem block_eq (bits size splits : ℕ) (coeff rows b : ℕ → ℕ) (rev : ℕ)
    (matrix : ℕ → ℕ → ℕ)
    (stored : ∀ e < splits, rows e = pack bits size (matrix e))
    (back : rev = reversePack bits size b)
    (fit : sumN (fun j => sumN (fun e => coeff e * matrix e j) splits) size *
      sumN b size < 2^bits) :
    block bits size splits coeff rows rev =
      sumN (fun j => sumN (fun e => coeff e * matrix e j) splits * b j) size := by
  have mix : sumN (fun e => coeff e * rows e) splits =
      pack bits size (fun j => sumN (fun e => coeff e * matrix e j) splits) := by
    simp only [pack, sumN_eq, Nat.shiftLeft_eq, sum_mul]
    rw [sum_comm (s := range size)]
    refine sum_congr rfl fun e he => ?_
    rw [stored e (mem_range.mp he)]
    simp only [pack, sumN_eq, Nat.shiftLeft_eq, mul_sum, mul_assoc]
  rw [block, mix, back, readDot_eq _ _ _ _ fit]

/-- The bound per matrix row can be shared by all ages. In particular,
    proving that fields fit does not require evaluating the mixed row. -/
theorem block_eq_of_bound (bits size splits limit : ℕ) (coeff rows b : ℕ → ℕ) (rev : ℕ)
    (matrix : ℕ → ℕ → ℕ)
    (stored : ∀ e < splits, rows e = pack bits size (matrix e))
    (back : rev = reversePack bits size b)
    (bound : ∀ e < splits, sumN (matrix e) size ≤ limit)
    (fit : sumN coeff splits * limit * sumN b size < 2^bits) :
    block bits size splits coeff rows rev =
      sumN (fun j => sumN (fun e => coeff e * matrix e j) splits * b j) size := by
  apply block_eq bits size splits coeff rows b rev matrix stored back
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) fit
  simp only [sumN_eq, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (by rw [← sumN_eq]; exact bound e (mem_range.mp he))

#print axioms block_eq
#print axioms block_eq_of_bound
end JoinedAge
