import Uniform2754RimArithmeticDefPack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

open Polynomial

private theorem linearPower_degree (a b n : ℕ) :
    ((C b * X + C a)^n : Polynomial ℕ).natDegree ≤ n := by
  have e : (C b * X + C a : Polynomial ℕ).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  simpa using natDegree_pow_le_of_le n e

theorem rankPoly_degree (p : Pattern) (t : Word) (c f : ℕ) :
    (rankPoly p t c f).natDegree ≤ c + f :=
  natDegree_mul_le_of_le (linearPower_degree _ _ c) (linearPower_degree _ _ f)

theorem poolPoly_degree (p : Pattern) (c f : ℕ) (L : List (Word × ℕ)) :
    (poolPoly p c f L).natDegree ≤ c + f := by
  induction L with
  | nil => simp [poolPoly]
  | cons z L ih =>
    simp only [poolPoly,List.map_cons,List.sum_cons]
    exact natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (rankPoly_degree _ _ _ _)) ih

theorem poolPoly_mass (p : Pattern) (c f : ℕ) (hp : p.length = 4) (hc : c+f ≤ 78) :
    (poolPoly p c f words).eval 1 < 2^1536 := by
  rw [poolPoly_eval]
  simpa only [packedRanks,mul_one] using packed_bound p c f hp hc

#print axioms poolPoly_degree
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
