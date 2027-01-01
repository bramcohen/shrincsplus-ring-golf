import Uniform2754ChainPrefixProofOpenPrice
import Uniform2754ChainLateProofDefs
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

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
