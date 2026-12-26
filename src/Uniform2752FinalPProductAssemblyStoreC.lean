import Uniform2752FinalPProductAssemblyC
import Uniform2752FinalPProductAssemblyStore

/-!
Statement and proofs; built by the lead before landing.

Statement first. `tables_of_receipts_storeC`: `tables_of_receipts_storeC` (Uniform2752FinalPProductAssemblyStoreB, on main) with `CellDataC` (no `hmean` field) in place of `CellDataC`; tables `qMeanSC A D`, `qFeeSC A D`, `quoteDiagSC A D`
(same formulas) and the same three conclusions. Adapted from `Uniform2752FinalPProductAssemblyStoreB`; changes: `B` -> `C` in the names. Open inputs: the `CellDataC` fields (status (c)); the aligned half has none.
Joint satisfiability: not claimed.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def qMeanSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alMean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alFee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagSC (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataC k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alDiag k i else Load.unitCap k * (D k i h).diagRoot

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
      exact aligned_mean k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeSC
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact aligned_fee k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagSC
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact cellDiag_aligned_main k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms tables_of_receipts_storeC
end
end Uniform2754.ChainDetailed
