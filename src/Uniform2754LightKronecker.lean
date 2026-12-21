import Alias29Radix
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
/-!
UNTESTED (not built by the author).

Kronecker substitution for packed digit vectors.  A digit vector `a` of length `la` is packed as
`encode R la a = ∑ j < la, a j * R^j` (`Alias29.Radix.encode`).  The product of two packed vectors is the packed
convolution: `encode R la a * encode R lb b = encode R (la+lb+1) (conv a b)`, `conv a b n = ∑ i+j=n, a i * b j`
(`encode_mul`), and when every convolution entry stays below the base the digits of the Nat product are the entries
of the convolution (`kronecker_digit`).  One kernel multiplication of two packed numbers then replaces all the
scalar products of the convolution.  No `sorry`.
-/
namespace Uniform2754.LightKronecker
open Finset Alias29.Radix

/-- The polynomial with coefficients `a 0, ..., a (l-1)`. -/
noncomputable def poly (l : Nat) (a : Nat → Nat) : Polynomial Nat :=
  ∑ i ∈ range l, Polynomial.C (a i) * Polynomial.X ^ i

/-- The convolution of two digit vectors. -/
def conv (a b : Nat → Nat) (n : Nat) : Nat := ∑ p ∈ antidiagonal n, a p.1 * b p.2

theorem poly_coeff (l : Nat) (a : Nat → Nat) (ha : ∀ i, l ≤ i → a i = 0) (n : Nat) :
    (poly l a).coeff n = a n := by
  unfold poly
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  by_cases h : n < l
  · simp [h]
  · simp [h, ha n (by omega)]

theorem poly_eval (R l : Nat) (a : Nat → Nat) : (poly l a).eval R = encode R l a := by
  simp only [poly, encode, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

theorem poly_natDegree (l : Nat) (a : Nat → Nat) (ha : ∀ i, l ≤ i → a i = 0) :
    (poly l a).natDegree ≤ l :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [poly_coeff l a ha]
    exact ha N (by omega)

theorem encode_mul (R la lb : Nat) (a b : Nat → Nat) (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ i, lb ≤ i → b i = 0) :
    encode R la a * encode R lb b = encode R (la + lb + 1) (conv a b) := by
  have hdeg : (poly la a * poly lb b).natDegree < la + lb + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (poly_natDegree la a ha) (poly_natDegree lb b hb)))
  calc encode R la a * encode R lb b
      = (poly la a).eval R * (poly lb b).eval R := by rw [poly_eval, poly_eval]
    _ = (poly la a * poly lb b).eval R := (Polynomial.eval_mul).symm
    _ = ∑ i ∈ range (la + lb + 1), (poly la a * poly lb b).coeff i * R ^ i :=
        Polynomial.eval_eq_sum_range' hdeg R
    _ = encode R (la + lb + 1) (conv a b) := by
        unfold encode
        refine sum_congr rfl fun i _ => ?_
        rw [Polynomial.coeff_mul]
        simp only [poly_coeff la a ha, poly_coeff lb b hb, conv]

theorem kronecker_digit (R la lb : Nat) (hR : 0 < R) (a b : Nat → Nat) (ha : ∀ i, la ≤ i → a i = 0)
    (hb : ∀ i, lb ≤ i → b i = 0) (hlt : ∀ n, conv a b n < R) (n : Nat) (hn : n ≤ la + lb) :
    unpack R (encode R la a * encode R lb b) n = conv a b n := by
  rw [encode_mul R la lb a b ha hb]
  exact extract R hR (la + lb + 1) (conv a b) (fun m _ => hlt m) n (by omega)

#print axioms encode_mul
#print axioms kronecker_digit
end Uniform2754.LightKronecker
