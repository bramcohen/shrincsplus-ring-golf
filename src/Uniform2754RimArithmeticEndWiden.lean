import Uniform2754RimArithmeticEndDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

open Polynomial

/-- Change radix for a known polynomial of degree ≤ n. In particular,
setting B = 1 recovers the sum of all coefficients of the kernel. -/
def changeRadix (A B : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | n+1, z => z % A + B * changeRadix A B n (z / A)

theorem changeRadix_eq (A B n : ℕ) (P : Polynomial ℕ)
    (hm : P.eval 1 < A) (hd : P.natDegree ≤ n) :
    changeRadix A B n (P.eval A) = P.eval B := by
  have splitAt (Q : Polynomial ℕ) (t : ℕ) :
      Q.eval t = Q.coeff 0 + t * Q.divX.eval t := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add Q]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,add_comm]
  induction n generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
    simp [changeRadix]
  | succ n ih =>
    rw [splitAt P 1,one_mul] at hm
    have hd' : P.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hc : P.coeff 0 < A := by omega
    rw [changeRadix, splitAt P A, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add,
      ih _ (by omega) hd', ← splitAt P B]

theorem changePackedRanks (p : Pattern) (c f B : ℕ) (hp : p.length = 4) (hc : c+f ≤ 78) :
    changeRadix (2^1536) B (c+f) (packedRanks p c f (2^1536)) = packedRanks p c f B := by
  rw [← poolPoly_eval, ← poolPoly_eval]
  exact changeRadix_eq _ _ _ _ (poolPoly_mass p c f hp hc) (poolPoly_degree p c f words)

/-- z can be shared across all columns and sources. Its degree d = c + f
sets the number of digits, independently of the signed column. -/
def reusedDot (d z : ℕ) (q : ℕ → ℤ) : ℤ :=
  let s := columnShift q d
  let B := 2^(1536 + ((158*s).log2+1))
  (32400:ℤ)^(78-d) *
    signedDotDigit d s B (changeRadix (2^1536) B d z) (changeRadix (2^1536) 1 d z) q

theorem reusedDot_eq (p : Pattern) (c f : ℕ) (q : ℕ → ℤ)
    (hp : p.length = 4) (hc : c+f ≤ 78) :
    reusedDot (c+f) (packedRanks p c f (2^1536)) q =
      ((List.range (c+f+1)).map fun i => (kernel p c f i:ℤ) * q i).sum := by
  rw [← safeDot_eq p c f q hp hc]
  simp only [reusedDot, safeDot, packedKernelDot, ← Nat.sub_sub,
    changePackedRanks p c f _ hp hc]

#print axioms reusedDot_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
