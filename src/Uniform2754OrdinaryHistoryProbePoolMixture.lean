import Uniform2754OrdinaryHistoryProbePoolPowers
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


open RimArithmetic (Word rankRate rationalRow)

section
theorem listRange (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n,f i := by
  rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]

theorem rowInner (p : RimArithmetic.Pattern) (c f n : ℕ) (u v x : ℚ) :
    (∑ i ∈ range (c+f+1),rankRate p c f i *
      ∑ j ∈ range (n+1),(n.choose j:ℚ)*x^(n-j)*(u^i*v^j)) =
      (x+v)^n * avg (fun t => affine p t u^c * (primary p t u/256)^f) / 16 := by
  have step (i : ℕ) :
      (∑ j ∈ range (n+1),(n.choose j:ℚ)*x^(n-j)*(u^i*v^j)) = (x+v)^n * u^i := by
    rw [←binomial,sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [step]
  rw [mul_div_assoc,←avgPowers,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem rowValue (p : RimArithmetic.Pattern) (A c h d : ℕ) (v : RimArithmetic.Cut)
    (u y : ℚ) :
    rationalRow A (fun _ i j => u^i*y^j) p v d c h =
      avg (fun t => affine p t u^c *
        (((A:ℚ)-d)/256+y+primary p t u/256)^h) / 16 := by
  unfold rationalRow
  simp only [listRange,rowInner]
  simp only [←mul_div_assoc,←mul_assoc,←sum_div]
  rw [avgSum (g := fun f t => affine p t u^c * (primary p t u/256)^f)]
  apply congrArg (· / (16:ℚ))
  apply congrArg avg
  funext t
  rw [←binomial,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
end

theorem rowCombination {α : Type} (S : Finset α) (m : α → ℚ) (T : α → RimArithmetic.Rates)
    (A : ℕ) (p : RimArithmetic.Pattern) (v : RimArithmetic.Cut) (d c h : ℕ) :
    rationalRow A (fun z i j => ∑ a ∈ S,m a*T a z i j) p v d c h =
      ∑ a ∈ S,m a * rationalRow A (T a) p v d c h := by
  unfold rationalRow
  simp only [listRange,mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro f _
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

theorem rowMixture {α : Type} (S : Finset α) (m x y : α → ℚ) (T : RimArithmetic.Rates)
    (A : ℕ) (p : RimArithmetic.Pattern) (v : RimArithmetic.Cut) (d c h : ℕ)
    (price : ∀ i j,i+j≤c+h → T v i j = ∑ a ∈ S,m a*(x a^i*y a^j)) :
    rationalRow A T p v d c h =
      ∑ a ∈ S,m a * (avg (fun t => affine p t (x a)^c *
        (((A:ℚ)-d)/256+y a+primary p t (x a)/256)^h) / 16) := by
  let R : α → RimArithmetic.Rates := fun a _ i j => x a^i * y a^j
  suffices rationalRow A T p v d c h =
      rationalRow A (fun z i j => ∑ a ∈ S,m a*R a z i j) p v d c h by
    rw [this,rowCombination]
    simp only [R,rowValue]
  unfold rationalRow
  simp only [listRange]
  apply sum_congr rfl
  intro f hf
  apply congrArg ((h.choose f:ℚ) * ·)
  apply sum_congr rfl
  intro i hi
  apply congrArg (rankRate p c f i * ·)
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hf hi hj
  rw [price i j (by omega)]
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
