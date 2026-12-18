import Uniform2754OrdinaryHistoryProbePickJoinLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H] (e : N ⊕ Fin n ≃ H)
    (T : H → Finset X) (C : N → Center.Row p w)
    (cost : ∀ j,T (e (.inl j))=(C j).pool)

include cost in
theorem withinSlice (q : Vector11) (s : SampleIndex) :
    (∑ x ∈ Fintype.piFinset T,Reentry.avg fun u => Reentry.avg (suffixTarget w q (p ∘ x) s u)) =
      ∑ d : N → Rim.Draw Vector11,Rim.drawMass uniformRank d *
      ∑ x ∈ Center.pool C,∑ y ∈ outfits (fun j => T (e (.inr j))),
        (∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y := by
  rw [uniformAtoms T (fun x => suffixTarget w q (p ∘ x) s)]
  let f := fun d : N → Rim.Draw Vector11 => fun x : N → X => fun y : Fin n → Rest X =>
    Rim.drawMass uniformRank d * ((∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y)
  trans ∑ y ∈ outfits T,f (onCenter e y) (centerPaths e y) (onOther e y)
  · apply sum_congr rfl
    intro y _
    rw [splitMass e y,mul_assoc]
    exact congrArg (fun z => Rim.drawMass uniformRank (onCenter e y) *
      ((∏ k,uniformRank (onOther e y k).2 / 1020)*z)) (localValueEq s q w p e y)
  rw [byLabels]
  simp only [f,mul_sum,cost,Center.pool]

include cost in
theorem meanSlice (q : Vector11) :
    (Reentry.avg fun y : ↥(Tree.words 4) => Reentry.avg fun z : ↥(Tree.words 4) =>
       ∑ x ∈ Fintype.piFinset T,Wide.finalValue (futurePath w y z false false) (p ∘ x)) =
      sliceCost uniformRank C q (fun j => T (e (.inr j))) := by
  have cross {A B : Type} [Fintype A] (S : Finset B) (f : A → B → ℚ) :
      (Reentry.avg fun t => ∑ j ∈ S,f t j) = ∑ j ∈ S,Reentry.avg (fun t => f t j) := by
    unfold Reentry.avg
    rw [sum_comm,sum_div]
  conv_lhs =>
    enter [1,y]
    rw [cross]
  rw [cross]
  simp_rw [suffixAverage _ q]
  rw [sum_comm]
  unfold sliceCost
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,withinSlice e T C cost]
  simp only [mul_sum,localValue,outfits,mul_assoc]

#print axioms meanSlice
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
