import Uniform2753LatePool
import Uniform2754ChainPrefixProofOpenPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Contacts Batch Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

abbrev Cell := Fin 3 × Fin 28
def upperCells : Finset Cell := univ ×ˢ (univ.filter fun i : Fin 28 => 7 ≤ i.val+1)
def eligible (g : ℕ) := upperCells.filter fun x => g ≤ x.2.val+1

def openItem (j g : ℕ) (x : Cell) :=
  scale x.1 x.2 * occurrenceCost (GapEdges.byWidth j g) x.1 (x.2.val+1)

theorem openSum (j : Fin 44) (lo : 32 ≤ j.val) (hi : j.val < 34) :
    (∑ x ∈ upperCells, incomplete j x.1 x.2) ≤
      ∑ g ∈ Icc 1 28, ∑ x ∈ eligible g, openItem j.val g x := by
  simp only [eligible,sum_filter]
  rw [sum_comm (s := Icc 1 28)]
  refine sum_le_sum fun x hx => ?_
  have lower := (mem_filter.mp (mem_product.mp hx).2).2
  have top := x.2.isLt
  rw [incomplete,if_pos hi,← sum_filter]
  have sub : (Icc 1 28).filter (fun g => g ≤ x.2.val+1) = Icc 1 (x.2.val+1) := by
    ext g
    simp only [mem_filter,mem_Icc]
    omega
  rw [sub]
  simp only [openItem,← mul_sum]
  exact mul_le_mul_of_nonneg_left (GapEdges.addWidths (by omega) (by omega) lo hi)
    (by unfold scale Load.commonPrice Load.common; positivity)

theorem residualLimit (projected : ℚ) (fee : ℕ → ℕ → ℚ)
    (p : (∑ x ∈ upperCells, adjustment x.1 x.2) ≤ projected)
    (o : ∀ j ∈ ({32,33} : Finset ℕ), ∀ g ∈ Icc 1 28,
       (∑ x ∈ eligible g, openItem j g x) ≤ fee j g) :
    (∑ k, ∑ i, sparePart k i) ≤ projected + (∑ g ∈ Icc 1 28, fee 32 g) + ∑ g ∈ Icc 1 28, fee 33 g := by
  have eq : (∑ k, ∑ i, sparePart k i) =
      ∑ x ∈ upperCells, (adjustment x.1 x.2 + missingCost x.1 x.2) := by
    rw [upperCells,sum_product]
    simp only [sum_filter,sparePart]
  rw [eq,sum_add_distrib]
  simp only [missingCost,sum_add_distrib]
  rw [← add_assoc]
  refine add_le_add (add_le_add p ?_) ?_
  · exact (openSum 32 (by decide) (by decide)).trans (sum_le_sum (o 32 (by simp)))
  · exact (openSum 33 (by decide) (by decide)).trans (sum_le_sum (o 33 (by simp)))
#print axioms residualLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
