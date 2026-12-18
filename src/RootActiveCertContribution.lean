import RootActiveCertSlice
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open Shared (price)
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
open Rank Rank.Light
def leftCell (i : Fin 31) (k : ℕ) (g : ℚ → ℚ) :=
  Cells.weight Windows.G i * umean (Fin (load i) → Rank.Path) (fun B =>
    umean (Draw i) (fun x => g (remaining i B (clean i B k) x)))
def restThree (k : ℕ) (g : ℚ → ℚ) := leftCell 6 k g + leftCell 7 k g + leftCell 8 k g
def delta (i : Fin 31) (k : ℕ) := Cells.weight Windows.G i * slice i k

theorem comparison (i : Fin 31) (k : ℕ) (g : ℚ → ℚ)
    (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x + y) :
    cell i g ≤ leftCell i k g + delta i k := by
  unfold cell leftCell delta
  rw [byRoute,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  rw [←umean_const (Fin (load i) → Rank.Path) (slice i k),←umean_add]
  apply umean_mono
  intro B
  apply le_trans _ (add_le_add le_rfl (sliceBound i B k))
  rw [←umean_add]
  apply umean_mono
  intro x
  have h := inc (remaining i B (clean i B k) x) _ (Light.floor i B (clean i B k) x).1
  unfold remaining at *
  rw [sub_add_cancel] at h
  exact h

theorem difference (k : ℕ) (g : ℚ → ℚ)
    (inc : ∀ x y, 0 ≤ y → g (x+y) ≤ g x + y) :
    three g - restThree k g ≤ delta 6 k + delta 7 k + delta 8 k := by
  have h := add_le_add (add_le_add (comparison 6 k g inc) (comparison 7 k g inc)) (comparison 8 k g inc)
  unfold three restThree
  linarith only [h]

theorem costs :
    delta 6 11 + delta 7 11 + delta 8 11 ≤ 35501/10000000 ∧
    delta 6 12 + delta 7 12 + delta 8 12 ≤ 789/10000000 := by decide +kernel

theorem priceAndMean :
    three price - restThree 11 price ≤ 35501/10000000 ∧
    three id - restThree 11 id ≤ 35501/10000000 ∧
    three price - restThree 12 price ≤ 789/10000000 ∧
    three id - restThree 12 id ≤ 789/10000000 :=
  ⟨(difference 11 price (fun _ _ h => Flex.fullIncrement h)).trans costs.1,
   (difference 11 id (fun _ _ _ => le_rfl)).trans costs.1,
   (difference 12 price (fun _ _ h => Flex.fullIncrement h)).trans costs.2,
   (difference 12 id (fun _ _ _ => le_rfl)).trans costs.2⟩
#print axioms priceAndMean
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
