import FocusWeights
namespace Short2755.Primary.RootGame.Focus
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
open _root_.Short2755.Primary.Grid.Join.Measure AllRows
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem discount (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    both w price + (r-core w r)*(∑ i ∈ range13, cell i price) ≤ r * both tightG price := by
  obtain ⟨_,_,_,ha,hb⟩ := ratios w r h
  have nn (x : ℚ) (hx : 0 ≤ x) : 0 ≤ price x := by
    have hd := (repricing .equal).1
    exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (div_nonneg (sq_nonneg _) (by positivity))
  unfold both Ledger.total RootInactive.amount
  rw [add_right_comm,mul_add,mul_sum,mul_sum,mul_sum]
  apply add_le_add
  · rw [range13,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have pos : 0 ≤ umean (Ledger.Hist i) (fun H => price (Ledger.obs i H)) :=
      umean_nonneg fun H => nn _ (umean_nonneg (RootPrice.nn (layer i) H))
    split
    · rename_i a
      have b := lighter w r h i (mem_filter.mpr ⟨mem_univ _,a⟩)
      unfold cell
      rw [←mul_assoc,←add_mul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ pos
      change Cells.weight w i + (r-core w r)*Cells.weight tightG i ≤ r*Cells.weight tightG i
      linarith only [b]
    · rw [add_zero,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha i) pos
  · apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i) (umean_nonneg fun H =>
      nn _ (umean_nonneg (RootPrice.nn (RootInactive.tier i) H)))

theorem allPrices (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ pool)
    (out : outside range13 z ≤ restCap) (w : Row) (hw : w ∈ tightTable) :
    both w price + z w ≤ budget w := by
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨a,b,c⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left hp a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr b)
  unfold AllRows.outside at side
  linarith only [discount w r h,hz w r h,main,side,c]
#print axioms allPrices
end
end Short2755.Primary.RootGame.Focus
