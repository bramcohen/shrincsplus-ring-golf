import Uniform2754OutsideTripleInteriorCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

def projected (G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ) (w : Fin 28 → ℚ)
    (j : Fin 44) : Rates := fun k i =>
  if inRange j ∧ 4 ≤ i.val+1 then
    w i * interiorMean k (i.val+1) (G j k i) else 0

/-- Replace the full interior minor + long + gap split in one step.
The outer edge charge is unchanged. -/
theorem interiorTotal {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ} {w : Fin 28 → ℚ}
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (InteriorCell j.val k (i.val+1) (G j k i) (w i))) :
    totalResidual ≤ (∑ j, tableCost (projected G w j)) + outsideEdge := by
  unfold totalResidual outsideEdge
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←tablePlus]
  apply tableMono
  intro k i
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside; unfold edge;omega
    have ht : j.val ≤ 34 := inside.2.trans (by decide)
    by_cases large : 4 ≤ i.val+1
    · obtain ⟨H⟩ := cells j inside k i large
      simp only [residual,projected,edgeRow,inside,large,no,true_and,false_and,if_false,
        if_true,if_neg (show ¬i.val+1 ≤ 2 by omega),add_zero]
      exact interiorCell H ht (by omega)
    simp only [residual,projected,edgeRow,inside,large,no,true_and,false_and,if_false,if_true,
      add_zero]
    split
    · exact le_rfl
    exact interiorTiny ht (by omega) k
  have edgeIff : edge j ↔ ¬covers j := by
    unfold edge covers; unfold inRange at inside; omega
  by_cases small : i.val+1 ≤ 2
  · simp [residual,projected,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [residual,projected,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

#print axioms interiorTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
