import ReserveWeights
namespace Short2755.Primary.RootGame.Reserve
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
open _root_.Short2755.Primary.Grid.Join.Measure AllRows
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem discountFor (a : Fin 31 → Prop) [DecidablePred a]
    (sub : ∀ i, a i → i.val < 13) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (bound : ∀ i ∈ univ.filter a, Cells.weight w i ≤ center w r * Cells.weight tightG i) :
    both w price + (r-core w r)*(∑ i ∈ range13, cell i price) +
      (core w r-center w r)*(∑ i ∈ univ.filter a, cell i price) ≤ r * both tightG price := by
  obtain ⟨_,_,_,ha,hb⟩ := ratios w r h
  have nn (x : ℚ) (hx : 0 ≤ x) : 0 ≤ price x := by
    have hd := (repricing .equal).1
    exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (div_nonneg (sq_nonneg _) (by positivity))
  unfold both
  rw [add_right_comm (Ledger.total w price),add_right_comm _ (RootInactive.amount w price)]
  unfold Ledger.total RootInactive.amount
  rw [mul_add,mul_sum,mul_sum,mul_sum,mul_sum]
  apply add_le_add
  · rw [range13,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have pos : 0 ≤ umean (Ledger.Hist i) (fun H => price (Ledger.obs i H)) :=
      umean_nonneg fun H => nn _ (umean_nonneg (RootPrice.nn (layer i) H))
    by_cases c : a i
    · have b := bound i (mem_filter.mpr ⟨mem_univ _,c⟩)
      rw [if_pos (sub i c),if_pos c]
      unfold cell
      rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ pos
      change Cells.weight w i + (r-core w r)*Cells.weight tightG i +
        (core w r-center w r)*Cells.weight tightG i ≤ r*Cells.weight tightG i
      linarith only [b]
    rw [if_neg c,add_zero]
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

theorem discount (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    both w price + (r-core w r)*(∑ i ∈ range13, cell i price) +
      (core w r-center w r)*(∑ i ∈ trio, cell i price) ≤ r * both tightG price :=
  discountFor (fun i => 6 ≤ i.val ∧ i.val ≤ 8) (by intros; omega) w r h (tightest w r h)

def trade : ℚ := 288/1000

theorem tradeBound (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    core w r-center w r ≤ center w r * trade := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem allPrices (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ pool)
    (out : outside range13 z ≤ restCap) (tilt : both tightG price + z tightG + trade*(outside trio z-sideCap) ≤ pool) (w : Row) (hw : w ∈ tightTable) :
    both w price + z w ≤ budget w := by
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨a,b,d,c⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left hp a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr d)
  by_cases other : outside trio z ≤ sideCap
  · have ten := mul_le_mul_of_nonneg_left other (sub_nonneg.mpr b)
    unfold AllRows.outside at side ten
    linarith only [discount w r h,hz w r h,main,side,ten,c]
  have ten := mul_le_mul_of_nonneg_left tilt a
  have shiftBound := mul_le_mul_of_nonneg_right (tradeBound w r h) (sub_nonneg.mpr (le_of_not_ge other))
  unfold AllRows.outside at side ten shiftBound
  linarith only [discount w r h,hz w r h,side,ten,shiftBound,c]
#print axioms allPrices
end
end Short2755.Primary.RootGame.Reserve
