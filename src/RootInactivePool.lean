import RootInactiveCells
import RootIntegrationCombined
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
open ShrincsGolfCandidate.CodeW Finset _root_.Short2755.Primary.Grid.Join.Measure Windows Credit Coverage Shared
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
noncomputable section
def both (w : Row) (g : ℚ → ℚ) := Ledger.total w g + amount w g
def heavy (x : ℚ) := x - clip x
def light2 (x : ℚ) := (clip x)^2
theorem mono (w : Row) {f g : ℚ → ℚ} (le : ∀ x, 0 ≤ x → f x ≤ g x) :
    both w f ≤ both w g := by
  apply add_le_add
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (umean_mono fun H =>
      le _ (umean_nonneg (RootPrice.nn (layer i) H))) (Cells.nonneg w i)
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (umean_mono fun H =>
      le _ (umean_nonneg (RootPrice.nn (tier i) H))) (weightNN w i)

theorem nn (w : Row) {g : ℚ → ℚ} (h : ∀ x, 0 ≤ x → 0 ≤ g x) : 0 ≤ both w g := by
  apply add_nonneg
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (Cells.nonneg w i) (umean_nonneg fun H =>
      h _ (umean_nonneg (RootPrice.nn (layer i) H)))
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (weightNN w i) (umean_nonneg fun H =>
      h _ (umean_nonneg (RootPrice.nn (tier i) H)))

theorem eqCost (w : Row) :
    both w price = both w heavy + both w light2 / (4*d .equal) := by
  unfold both Ledger.total amount
  simp only [price,heavy,light2,div_eq_mul_inv,umean_add,umean_mul_right,mul_add,
    sum_add_distrib,←mul_assoc,←sum_mul]
  ring

def pooled (w : Row) (z : ℚ) : Raw :=
  ⟨(both w id + z)/scale,(both w heavy + z)/scale,Cap.U w,Cap.F w,
     both w light2/scale^2,fun _ => (both w heavy + z)/scale⟩
def room (w : Row) := (part false w).m + Flex.ratio*(part true w).m

theorem within (w : Row) (hw : w ∈ tightTable) (z : ℚ) (hz : 0 ≤ z)
    (m : both w id + z ≤ room w) (c : both w price + z ≤ Flex.budget w) :
    Flex.Bounds w (pooled w z) := by
  have hd := (repricing .equal).1
  have hp : 0 ≤ both w heavy :=
    nn w fun x _ => sub_nonneg.mpr (min_le_left _ _)
  have hm : both w heavy ≤ both w id := mono w (fun x hx => sub_le_self x (le_min hx (by positivity)))
  have hs : 0 ≤ both w light2 := nn w fun _ _ => sq_nonneg _
  constructor <;> simp only [pooled,Raw.norm,Flex.payAll,Shared.payAll,normScalar,normSquare]
  · exact m
  · exact (Cap.table w hw).2.1
  · exact (Cap.table w hw).2.2.2.le
  · exact ⟨add_nonneg hp hz,add_le_add hm le_rfl⟩
  · exact le_add_of_nonneg_right (div_nonneg hs (by positivity))
  · rw [eqCost] at c
    exact (add_right_comm _ _ _).le.trans c

open Ledger.Combined in
theorem finish (n : ℕ) (low : 761376 ≤ n) (high : n ≤ 2^127) (prob : ℚ)
    (plan : Row → Ledger.Combined.Plan) (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (m : ∀ w ∈ tightTable, Ledger.Combined.weighted w (fun j => min (Ledger.Combined.routeMean j) (Ledger.Combined.cutMean j)) +
      (kept w id + 1/10^9) + z w ≤ room w)
    (c : ∀ w ∈ tightTable, Ledger.Combined.weighted w (fun j => Ledger.Combined.limit j (plan w)) +
      (kept w price + 1/10^9) + z w ≤ Flex.budget w)
    (game : ∀ w ∈ tightTable, w.lo ≤ n → n ≤ w.hi → RateAudit.Evidence n prob w (pooled w (z w))) :
    prob ≤ n*(Flex.tighter/2^127) := by
  apply RateAudit.close n low high prob (fun w => pooled w (z w)) _ game
  intro w hw
  have a := Ledger.Combined.compare w (plan w)
  apply within w hw _ (pos w hw)
  · exact (add_le_add (add_le_add a.1 (cut w hw id (fun _ _ _ => le_rfl))) le_rfl).trans (m w hw)
  · exact (add_le_add (add_le_add a.2 (cut w hw price (fun _ _ h => Flex.fullIncrement h))) le_rfl).trans (c w hw)
#print axioms finish
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInactive
