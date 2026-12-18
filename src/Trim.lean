import Fiber
import Amount
import Binomial
namespace Short2755.Primary.Grid.Join.CoverageSplit.Rare
open ShrincsGolfCandidate.CodeW Finset Measure Windows Credit Coverage Shared Ledger
open Placement.Decode
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def endAt (i : Fin 31) (t : Choice) := RootPrice.ownerAt (16*2^layer i) t 14
def CapAt (i : Fin 31) :=
  ∀ j, umean Choice (fun t => if endAt i t = j then 1 else 0) ≤ 9/4096
theorem bridge {U n r D : ℕ} (cfg : Config U n r D) (i : Fin 31)
    (e : Choice ≃ Routed U n r D)
    (align : ∀ t, endAt i t = Repeat.terminal (e t)) : CapAt i := by
  intro j
  simp_rw [align]
  exact (umean_equiv e (fun x => if Repeat.terminal x = j then 1 else 0)).le.trans (Repeat.cap cfg j)

def keep (i : Fin 31) (k : ℕ) (H : Hist i) (t : Choice) :=
  if k ≤ (hits (endAt i) (endAt i t) H).card then 0 else RootPrice.score (layer i) H t

def dropCost (i : Fin 31) (k : ℕ) (H : Hist i) (t : Choice) :=
  if k ≤ (hits (endAt i) (endAt i t) H).card then RootPrice.score (layer i) H t else 0

theorem perTarget (i : Fin 31) (h : CapAt i) (k : ℕ) (t : Choice) :
    umean (Hist i) (fun H => dropCost i k H t) ≤ cost i k := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (tail (q:=load i) (endAt i) (endAt i t) k (h _))
    (show 0 ≤ scale * ((slot (layer i) : ℚ)/Zm) from mul_nonneg scale_pos.le (by positivity)))
  rw [←umean_mul_left]
  apply umean_mono
  intro H
  unfold dropCost RootPrice.score
  have := scale_pos
  split_ifs <;> simp; positivity

def trimmed (i : Fin 31) (k : ℕ) (H : Hist i) := umean Choice (keep i k H)
theorem reduce (g : ℚ → ℚ) (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x+y)
    (i : Fin 31) (h : CapAt i) (k : ℕ) :
    umean (Hist i) (fun H => g (obs i H)) ≤
      umean (Hist i) (fun H => g (trimmed i k H)) + cost i k := by
  have step (H : Hist i) :
      g (obs i H) ≤ g (trimmed i k H) + umean Choice (dropCost i k H) := by
    have eq : obs i H = trimmed i k H + umean Choice (dropCost i k H) := by
      unfold trimmed
      rw [←umean_add]
      apply umean_congr
      intro t
      unfold keep dropCost
      split <;> simp
    rw [eq]
    exact inc _ _ (umean_nonneg (fun t => by
      unfold dropCost
      split
      · exact RootPrice.nn _ _ _
      · exact le_rfl))
  apply (umean_mono step).trans
  rw [umean_add]
  apply add_le_add le_rfl
  have swap : umean (Hist i) (fun H => umean Choice (dropCost i k H)) =
      umean Choice (fun t => umean (Hist i) (fun H => dropCost i k H t)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_right_comm]
  rw [swap]
  exact (umean_mono (perTarget i h k)).trans (umean_const Choice (cost i k)).le

def partialBill (w : Row) (g : ℚ → ℚ) (k : ℕ) :=
  ∑ i, Cells.weight w i * umean (Hist i) (fun H => g (trimmed i k H))
theorem payCut (w : Row) (hw : w ∈ tightTable) (h : ∀ i, CapAt i)
    (g : ℚ → ℚ) (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x+y)
    {k : ℕ} {x : ℚ} (hx : 0 ≤ x) (hcost : ∀ i, cost i k ≤ x * Cells.baseline i) :
    Ledger.total w g ≤ partialBill w g k + x * (part true w).m := by
  apply le_trans _ (add_le_add le_rfl (budget w hw hx hcost))
  unfold partialBill
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (reduce g inc i (h i) k) (Cells.nonneg w i)

theorem paired (w : Row) (hw : w ∈ tightTable) (h : ∀ i, CapAt i) :
    Ledger.total w id ≤ partialBill w id 16 + (1/20000) * (part true w).m ∧
    Ledger.total w price ≤ partialBill w price 16 + (1/20000) * (part true w).m :=
  ⟨payCut w hw h id (fun _ _ _ => le_rfl) (by norm_num) sixteen,
   payCut w hw h price (fun _ _ hy => Flex.fullIncrement hy) (by norm_num) sixteen⟩
#print axioms bridge
#print axioms paired
end
end Short2755.Primary.Grid.Join.CoverageSplit.Rare
