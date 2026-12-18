import Uniform2754OrdinaryHistoryProbePoolAxis
import Uniform2754RimArithmeticDefPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Polynomial
open RimArithmetic (rankPoly Word)
theorem linearDegree (a b k : ℕ) :
    natDegree ((C b * Polynomial.X + C a : Polynomial ℕ)^k) ≤ k := by
  have step : natDegree (C b * Polynomial.X + C a : Polynomial ℕ) ≤ 1 := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact (natDegree_mul_le).trans (by simp)
  simpa using natDegree_pow_le_of_le k step

theorem rankEval (p : RimArithmetic.Pattern) (t : Word) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), (RimArithmetic.coeff p t c f i:ℚ)*u^i) =
      ((RimArithmetic.a p t:ℚ)+RimArithmetic.b p t*u)^c *
      ((RimArithmetic.x 0 p t:ℚ)+RimArithmetic.y 0 p t*u)^f := by
  have degree : (rankPoly p t c f).natDegree < c+f+1 := by
    unfold rankPoly
    exact Nat.lt_succ_of_le (natDegree_mul_le.trans
      (Nat.add_le_add (linearDegree _ _ _) (linearDegree _ _ _)))
  have e := eval₂_eq_sum_range' (Nat.castRingHom ℚ) degree u
  simp only [RimArithmetic.rankPoly_coeff,Nat.coe_castRingHom] at e
  rw [←e,rankPoly]
  simp only [eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,Nat.coe_castRingHom]
  rw [add_comm (_ * u),add_comm (_ * u)]

def primary (p : RimArithmetic.Pattern) (t : Word) (u : ℚ) :=
  ((RimArithmetic.x 0 p t:ℚ)+RimArithmetic.y 0 p t*u)/32400

theorem evalNormalized (p : RimArithmetic.Pattern) (t : Word) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), (RimArithmetic.coeff p t c f i:ℚ)*u^i) /
        (32400^(c+f)*256^f) =
      affine p t u ^ c * (primary p t u/256)^f := by
  rw [rankEval,affine,primary,pow_add,div_pow,div_pow,div_pow]
  ring
#print axioms evalNormalized
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
