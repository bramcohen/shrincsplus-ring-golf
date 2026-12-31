import Uniform2752FinalPProductAssembly
import Uniform2752ColumnsScalarCell

/- Cover the aligned branch with the proved literal cell. The 2752
   instantiation uses the empty aligned set in each of the three rates. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.ScalarStore
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def mean (k : Fin 3) (i : Fin 28) : ℚ :=
  repairRate k i + Load.unitCap k * (ScalarCell.scalarCell k i).meanRoot

def fee (k : Fin 3) (i : Fin 28) : ℚ :=
  repairRate k i + Load.unitCap k * (ScalarCell.scalarCell k i).feeRoot

def diag (k : Fin 3) (i : Fin 28) : ℚ :=
  Load.unitCap k * (ScalarCell.scalarCell k i).diagRoot

def qMeanS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.mean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.fee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.diag k i else Load.unitCap k * (D k i h).diagRoot

theorem tables_of_receipts_store (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → CellData k i) :
    (∀ k i, tableRead Load.linearFee k i ≤ qMeanS A D k i) ∧
    (∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFeeS A D k i) ∧
    (∀ k i, rd k i Draw2754P.ordDiag ≤ quoteDiagS A D k i) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold qMeanS
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeS
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagS
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.2
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms tables_of_receipts_store
end
end Uniform2754.ChainDetailed.ScalarStore
