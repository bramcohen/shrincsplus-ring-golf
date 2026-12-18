import Uniform2754OrdinaryHistoryProbePoolPolynomial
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


open RimArithmetic (Word Pattern rankRate)

theorem wordPowers (p : RimArithmetic.Pattern) (c f : ℕ) (u : ℚ)
    (L : List (Word × ℕ)) :
    (∑ i ∈ range (c+f+1),
      ((L.map fun z => z.2 * RimArithmetic.coeff p z.1 c f i).sum:ℚ) /
          (32400^(c+f+1) * 256^f) * u^i) =
    (L.map fun z => (z.2:ℚ) *
      (affine p z.1 u ^ c * (primary p z.1 u/256)^f)).sum / 32400 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_div,add_mul,
      sum_add_distrib]
    rw [ih,←evalNormalized]
    apply congrArg (· + _)
    rw [sum_div,mul_sum,sum_div]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem avgPowers (p : RimArithmetic.Pattern) (c f : ℕ) (u : ℚ) :
    (∑ i ∈ range (c+f+1), RimArithmetic.rankRate p c f i * u^i) =
      avg (fun t => affine p t u ^ c * (primary p t u/256)^f) / 16 := by
  unfold RimArithmetic.rankRate avg
  rw [wordPowers]
  ring

theorem binomial (x y : ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j:ℚ) * x^(n-j) * y^j) = (x+y)^n := by
  rw [add_comm x,add_pow]
  apply sum_congr rfl
  intro i _
  ring

theorem avgSum {α : Type} (S : Finset α) (g : α → Word → ℚ) (d : α → ℚ) :
    (∑ i ∈ S,d i * avg (g i)) = avg (fun t => ∑ i ∈ S,d i * g i t) := by
  unfold avg
  simp only [←mul_div_assoc,←sum_div]
  apply congrArg (· / (2025:ℚ))
  generalize RimArithmetic.words = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    rw [mul_sum (a := (z.2:ℚ))]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

#print axioms avgPowers
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
