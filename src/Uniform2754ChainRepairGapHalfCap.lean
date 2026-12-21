import Uniform2754ChainRepairGapFourMasks
import Uniform2754SmallWide

/-! A checked envelope on each completed row controls the reflected convolution.
Only coefficients below the requested length need to stay below the radix. -/
namespace Uniform2754.RingHalf
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2500000

def Cap (N A B : ℕ) (p : ℕ[X]) := ∀ d < N, p.coeff d ≤ A * B^d

variable {N A B C' : ℕ} {p q : ℕ[X]}

theorem Cap.add (h : Cap N A B p) (k : Cap N C' B q) : Cap N (A+C') B (p+q) := by
  intro d hd
  rw [coeff_add,add_mul]
  exact Nat.add_le_add (h d hd) (k d hd)

theorem Cap.mul (h : Cap N A B p) (k : Cap N C' B q) :
    Cap N (N*(A*C')) B (p*q) := by
  intro d hd
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ _i ∈ range (d+1), (A*C') * B^d := by
      refine sum_le_sum fun i hi => ?_
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      refine le_trans (Nat.mul_le_mul (h i (by omega)) (k (d-i) (by omega))) ?_
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le le]
    _ ≤ _ := by
      rw [sum_const,card_range,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)

theorem Cap.sum {ι : Type} (s : Finset ι) {f : ι → ℕ[X]}
    (h : ∀ i ∈ s, Cap N A B (f i)) :
    Cap N (s.card*A) B (∑ i ∈ s, f i) := by
  intro d hd
  rw [Polynomial.finsetSum_coeff, mul_assoc, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => h i hi d hd

def Limited (N A B : ℕ) (v : Four ℕ[X]) := ∀ i j, Cap N A B (v i j)

theorem Limited.pairCap {u v : Four ℕ[X]} (hu : Limited N A B u) (hv : Limited N A B v) :
    Cap N (4*(N*(A*A))) B (pair u v) := by
  rw [show 4*(N*(A*A)) = N*(A*A) + N*(A*A) + N*(A*A) + N*(A*A) by ring]
  exact (((hu false false).mul (hv false false)).add
    ((hu true false).mul (hv false true)) |>.add
    ((hu false true).mul (hv true false))).add ((hu true true).mul (hv true true))

theorem join_bound {ι : Type} (s : Finset ι) {u v : ι → Four ℕ[X]}
    (hu : ∀ i ∈ s, Limited N A B (u i)) (hv : ∀ i ∈ s, Limited N A B (v i))
    {R : ℕ} (hb : 1 ≤ B) (room : s.card * (4*(N*(A*A))) * B^(N-1) < R) :
    ∀ d < N, (∑ i ∈ s, pair (u i) (v i)).coeff d < R := by
  intro d hd
  have h := Cap.sum s fun i hi => (hu i hi).pairCap (hv i hi)
  exact lt_of_le_of_lt (le_trans (h d hd)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))) room

theorem room29 : 2044 * (4*(30*((2^13)*(2^13)))) * (2^6)^(30-1) < (2^224 : ℕ) := by
  decide +kernel

#print axioms join_bound
#print axioms room29
end
end Uniform2754.RingHalf
