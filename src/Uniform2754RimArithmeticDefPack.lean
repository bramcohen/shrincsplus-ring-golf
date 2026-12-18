import Uniform2754RimArithmeticDefBound
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

set_option maxHeartbeats 1800000
open Polynomial

/-- A nonnegative integer polynomial with total coefficient mass below
the radix admits carry-free extraction at every position. -/
theorem packed_digit (i B : ℕ) (P : Polynomial ℕ) (h : P.eval 1 < B) :
    P.eval B / B^i % B = P.coeff i := by
  have e (Q : Polynomial ℕ) (n : ℕ) :
      Q.eval n = Q.coeff 0 + n * Q.divX.eval n := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add Q]
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,add_comm]
  induction i generalizing P with
  | zero =>
    rw [e P 1,one_mul] at h
    rw [pow_zero,Nat.div_one,e P B,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    rw [e P 1,one_mul] at h
    have hB : 0 < B := by omega
    rw [pow_succ',← Nat.div_div_eq_div_mul,e P B,Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (show P.coeff 0 < B by omega),zero_add,ih _ (by omega),Polynomial.coeff_divX]

noncomputable def rankPoly (p : Pattern) (t : Word) (c f : ℕ) : Polynomial ℕ :=
  (C (b p t) * X + C (a p t))^c * (C (y 0 p t) * X + C (x 0 p t))^f

private theorem line_coeff (m n k i : ℕ) :
    ((C n * X + C m)^k : Polynomial ℕ).coeff i = k.choose i * m^(k-i) * n^i := by
  have e : ((C n * X + C m)^k : Polynomial ℕ) =
      ((X+C m)^k).comp (C n * X) := by
    rw [pow_comp,add_comp,X_comp,C_comp]
  rw [e,comp_C_mul_X_coeff,coeff_X_add_C_pow,Nat.cast_id,mul_comm _ (k.choose i)]

private theorem sum_range_list (n : ℕ) (g : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, g k) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem rankPoly_coeff (p : Pattern) (t : Word) (c f i : ℕ) :
    (rankPoly p t c f).coeff i = coeff p t c f i := by
  rw [rankPoly,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_list]
  simp only [line_coeff,coeff]

noncomputable def poolPoly (p : Pattern) (c f : ℕ) (L : List (Word × ℕ)) : Polynomial ℕ :=
  (L.map fun z => C z.2 * rankPoly p z.1 c f).sum

def packedRanks (p : Pattern) (c f B : ℕ) : ℕ :=
  (words.map fun z => z.2 * (a p z.1 + b p z.1 * B)^c *
    (x 0 p z.1 + y 0 p z.1 * B)^f).sum

theorem poolPoly_eval (p : Pattern) (c f B : ℕ) :
    (poolPoly p c f words).eval B = packedRanks p c f B := by
  unfold packedRanks poolPoly
  generalize words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,ih]
    simp only [rankPoly,eval_mul,eval_pow,eval_add,eval_C,eval_X]
    rw [add_comm (_ * B),add_comm (_ * B),←mul_assoc]

theorem poolPoly_coeff (p : Pattern) (c f i : ℕ) (L : List (Word × ℕ)) :
    (poolPoly p c f L).coeff i = (L.map fun z => z.2 * coeff p z.1 c f i).sum := by
  unfold poolPoly
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,coeff_add,coeff_C_mul,ih,rankPoly_coeff]

theorem kernel_packed (p : Pattern) (c f i : ℕ) (hp : p.length = 4) (hc : c+f ≤ 78) :
    kernel p c f i = 32400^(78-c-f) *
      (packedRanks p c f (2^1536) / (2^1536)^i % (2^1536)) := by
  have hb : (poolPoly p c f words).eval 1 < 2^1536 := by
    rw [poolPoly_eval]
    simpa only [packedRanks, mul_one] using packed_bound p c f hp hc
  rw [←poolPoly_eval,packed_digit _ _ _ hb,poolPoly_coeff,kernel]

#print axioms kernel_packed
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
