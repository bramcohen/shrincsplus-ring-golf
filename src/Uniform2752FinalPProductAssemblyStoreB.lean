import Uniform2752FinalPProductAssemblyB
import Uniform2752FinalPProductAssemblyStore

/-!
Statement and proofs; built by the lead before landing.

Statement first. `tables_of_receipts_storeB`: the assembly of `Uniform2752FinalPProductAssemblyStore` (`tables_of_receipts_store`, on main) with `CellDataB` (Uniform2752FinalPProductAssemblyB) in place of `CellData`.
Adapted from `Uniform2752FinalPProductAssemblyStore`; changes: `CellData` -> `CellDataB` (so the diag quote off `A` is `unitCap k * qCell ..`, one cell-wide `d < 16`); the aligned half (`alMean`, `alFee`, `alDiag`, `aligned_mean`, `aligned_fee`, `cellDiag_aligned_main`, all on main) is unchanged.
Tables: `qMeanSB A D`, `qFeeSB A D`, `quoteDiagSB A D` (`if (k,i) in A then aligned quote else repairRate + unitCap k * meanRoot` resp. `.. feeRoot` resp. `unitCap k * diagRoot`).
Conclusion: `(forall k i, tableRead Load.linearFee k i <= qMeanSB A D k i) /\ (forall k i, tableRead trueDirectFee k i <= qFeeSB A D k i) /\ (forall k i, rd k i ordDiag <= quoteDiagSB A D k i)`.
Open inputs: the `CellDataB` fields (status (c)); the aligned half has none. Joint satisfiability: not claimed.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def qMeanSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alMean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alFee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagSB (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataB k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alDiag k i else Load.unitCap k * (D k i h).diagRoot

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
      exact aligned_mean k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeSB
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact aligned_fee k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagSB
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact cellDiag_aligned_main k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms tables_of_receipts_storeB
end
end Uniform2754.ChainDetailed
