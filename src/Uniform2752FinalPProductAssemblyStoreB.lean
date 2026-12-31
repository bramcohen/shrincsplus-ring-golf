import Uniform2752FinalPProductAssemblyB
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

def qMeanSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.mean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.fee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.diag k i else Load.unitCap k * (D k i h).diagRoot

theorem tables_of_receipts_storeB (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → CellDataB k i) :
    (∀ k i, tableRead Load.linearFee k i ≤ qMeanSB A D k i) ∧
    (∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFeeSB A D k i) ∧
    (∀ k i, rd k i Draw2754P.ordDiag ≤ quoteDiagSB A D k i) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold qMeanSB
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeSB
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.1
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagSB
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact (ScalarCell.scalarCell k i).bounds.2.2
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms tables_of_receipts_storeB
end
end Uniform2754.ChainDetailed
