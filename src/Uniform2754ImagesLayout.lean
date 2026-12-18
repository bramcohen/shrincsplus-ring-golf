import Uniform2754ImagesBias
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Alias29.Images.Tree
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def trees : Fin 4 → ℕ := ![1024*512*412,512*412,412,1]
abbrev Packet := (i : Fin 4) × Fin (trees i) × Fin (nGrps i.val)

theorem layout : ∀ l : Fin 4, nGrps l.val = ![43,83,43,35] l ∧
    trees l * nGrps l.val ≤ 2^40 := by decide +kernel

theorem count : Fintype.card Packet ≤ 4*2^40 := by
  rw [Fintype.card_sigma]
  apply le_trans (b:=∑ _ : Fin 4,(2:ℕ)^40)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (layout i).2
  simp

theorem tailSize : ∀ l : Fin 4,
    grpLeaves l.val (nGrps l.val - 1) = ![8,8,8,4] l := by decide +kernel

#print axioms count
#print axioms tailSize
end Alias29.U2754.Images
