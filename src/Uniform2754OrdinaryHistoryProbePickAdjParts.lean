import Uniform2754OrdinaryHistoryProbePickAdjPane
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Assignment Signed
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def postedPart (d e n m : ℕ) (P : Finset G → ℕ → ℚ) (i : ℕ) :=
  ∑ B : Finset G,∑ r ∈ range (d+1),
    if feasible d e B.card n m r ∧ channel d e B.card=i then P B r else 0

theorem fourParts (c : ℕ) (a : Full D G N W → Vectors) (P : Finset G → ℕ → ℚ)
    (limit : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      (∑ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
        mix (a (Assignment.pack B x)) (rateTable c) 0) ≤ P B r) :
    (∑ x,mix (a x) (rateTable c) 0) ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card D) (Fintype.card G) (Fintype.card N) (Fintype.card W) P i := by
  rw [Assignment.decompose]
  unfold postedPart
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro B _
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro r hr
  by_cases valid : feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r
  · have small : channel (Fintype.card D) (Fintype.card G) B.card ∈ range 4 := by
      rw [mem_range]
      unfold Assignment.channel
      split_ifs <;> decide
    simp only [valid,true_and,sum_ite_eq,if_pos small]
    exact limit B r hr valid
  have empty : Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r = ∅ :=
    eq_empty_of_forall_notMem fun x hx => valid (feasibleSide B r x hx)
  simp only [empty,sum_empty,valid,false_and,if_false,sum_const_zero,le_refl]

#print axioms fourParts
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
