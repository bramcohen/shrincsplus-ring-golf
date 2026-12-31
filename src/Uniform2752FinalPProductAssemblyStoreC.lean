import Uniform2752FinalPProductAssemblyC
import ProductScalarStore2752

/- The positive branches use the literal scalar bounds. The negative
   branches retain the supplied cell data. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def qMeanSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.mean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.fee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.diag k i else Load.unitCap k * (D k i h).diagRoot

theorem tables_of_receipts_storeC (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → CellDataC k i) :
    (∀ k i, tableRead Load.linearFee k i ≤ qMeanSC A D k i) ∧
    (∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFeeSC A D k i) ∧
    (∀ k i, rd k i Draw2754P.ordDiag ≤ quoteDiagSC A D k i) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold qMeanSC
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeSC
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagSC
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.2
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms tables_of_receipts_storeC
end
end Uniform2754.ChainDetailed
