import FlowCDF
import Mathlib.Algebra.Polynomial.Roots
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

-- Optional certificate using small distinct evaluations. This does not
-- assume integer source coefficients or a bound on carries.
def asPolynomial (l : ℕ) (a : ℕ → ℚ) : Polynomial ℚ :=
  ∑ n ∈ range (l+1), Polynomial.C (a n) * Polynomial.X^n

theorem polyIndex (l : ℕ) (a : ℕ → ℚ) (n : ℕ) (hn : n≤l) :
    (asPolynomial l a).coeff n = a n := by
  have m : n ∈ range (l+1) := mem_range.mpr (by omega)
  simp only [asPolynomial,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,m,if_true]

theorem polyValue (l : ℕ) (a : ℕ → ℚ) (x : ℚ) :
    (asPolynomial l a).eval x = ∑ n ∈ range (l+1), a n * x^n := by
  simp only [asPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem polyBound (l : ℕ) (a : ℕ → ℚ) : (asPolynomial l a).natDegree ≤ l := by
  unfold asPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact Nat.le_of_lt_succ (mem_range.mp hi))

theorem interpolate (l : ℕ) (a b : ℕ → ℚ)
    (h : ∀ x : Fin (l+1), (∑ n ∈ range (l+1), a n * (x.val:ℚ)^n) =
                            ∑ n ∈ range (l+1), b n * (x.val:ℚ)^n)
    (n : ℕ) (hn : n≤l) : a n = b n := by
  have inj : Function.Injective (fun x : Fin (l+1) => (x.val:ℚ)) := by
    intro x y eq
    apply Fin.ext
    change (x.val:ℚ) = y.val at eq
    exact_mod_cast eq
  have eq : asPolynomial l a = asPolynomial l b := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro i
      rw [polyValue,polyValue]
      exact h i
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (polyBound _ _) (polyBound _ _))
  rw [←polyIndex l a n hn,eq,polyIndex _ _ _ hn]

theorem certifyCounts (t : Fin 14) (b : Bool) (k r i : ℕ) (a : ℕ → ℤ)
    (h : ∀ x : Fin (k+r+1), (∑ n ∈ range (k+r+1), (a n:ℚ) * (x.val:ℚ)^n) =
      rankBuckets t (differenceAt (evalCDF x.val t b k r)) i)
    (n : ℕ) (hn : n≤k+r) : (a n:ℚ) = rawBins t b k r n i :=
  interpolate (k+r) (fun j => a j) (fun j => rawBins t b k r j i)
    (fun x => (h x).trans (radixBin _ _ _ _ _ _).symm) n hn

#print axioms certifyCounts
end
end Short2755.Primary.Trio.Track.Block.Flow
