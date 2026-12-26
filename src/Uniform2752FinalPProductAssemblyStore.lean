import Uniform2752FinalPProductAssembly
import Uniform2752FinalPCellDiagAlignedMain

/-!
Statement and proofs; built by the lead before landing.

Statement first. `tables_of_receipts_store`: the assembly of `Uniform2752FinalPProductAssembly` with the aligned half from the chain store, no `Plan` and no `Certified` anywhere.
Namespace `Uniform2754.ChainDetailed`. Adapted from `Uniform2752FinalPProductAssembly` (`tables_of_receipts`, `CellData`, the three tables); changes: on the aligned set `A` the three bounds come from
the receipt `authorized Small.Panel.allPages k i : ChainBins.Receipt (Event.width k) (plan store k i)` (no hypothesis: `allPages` is landed, as in `cellDiag_aligned_main`):
* mean (lane 0): `(ChainBins.cell k hn r).1 : tableRead Load.linearFee k i <= repairRate k i + ChainBins.ledger (plan store) 0 k i`, and `ledger_plan_eq store Mean.v (Mean.aligned ..) k i` rewrites
  the ledger to `unitCap k * expectation (i+1) (width k) (fun r => (Mean.v .. r : Q)/ChainGuard.U)`;
* fee (lane 16): `(ChainBins.cell k hn r).2 : tableRead Load.directFee k i <= repairRate k i + ChainBins.ledger (plan store) 16 k i`, `ledger_plan_eq store S9.v S9.prices k i` rewrites it to the same shape with
  `S9.v`, then `trueDirectFee_le` (as `avgMono`) gives the `trueDirectFee` bound (so the aligned fee quote is the loose one at lane 16);
* diag: `cellDiag_aligned_main k i` (`unitCap k * expectation .. / 2`).
All used lemmas are on main (`ChainBins.cell`, `ledger_plan_eq`, `Mean.aligned`, `S9.prices`, `cellDiag_aligned_main`); the missing-lemma check is therefore empty. Off `A` the Product cells use `CellData.bounds` as before.
Tables: `qMeanS A D`, `qFeeS A D`, `quoteDiagS A D` (`if (k,i) in A then aligned quote else repairRate + unitCap k * ..` resp. `unitCap k * diagRoot`).
Conclusion: `(forall k i, tableRead Load.linearFee k i <= qMeanS A D k i) /\ (forall k i, tableRead trueDirectFee k i <= qFeeS A D k i) /\ (forall k i, rd k i ordDiag <= quoteDiagS A D k i)`.
Open inputs: the `CellData` fields (status (c) as in the assembly: `hfee hdiag hrep hmean M rootCost`), the receipts `R` (status (a)); the aligned half has none. Joint satisfiability: not claimed.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def alMean (k : Fin 3) (i : Fin 28) : ℚ :=
  repairRate k i + Load.unitCap k * expectation (i.val+1) (Event.width k)
    (fun r => (Mean.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U)

def alFee (k : Fin 3) (i : Fin 28) : ℚ :=
  repairRate k i + Load.unitCap k * expectation (i.val+1) (Event.width k)
    (fun r => (S9.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U)

def alDiag (k : Fin 3) (i : Fin 28) : ℚ :=
  Load.unitCap k * expectation (i.val+1) (Event.width k)
    (fun r => (Mean.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) / 2

theorem aligned_mean (k : Fin 3) (i : Fin 28) : tableRead Load.linearFee k i ≤ alMean k i := by
  have h1 := (ChainBins.cell k (Nat.succ_pos i.val) (authorized _root_.Uniform2754.Small.Panel.allPages k i)).1
  have l : ChainBins.ledger (plan store) 0 k i = Load.unitCap k * expectation (i.val+1) (Event.width k)
      (fun r => (Mean.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) :=
    ledger_plan_eq store Mean.v (fun k i r hr => Mean.aligned k i r hr) k i
  have h2 : tableRead Load.linearFee k i ≤ repairRate k i + ChainBins.ledger (plan store) 0 k i := h1
  rw [l] at h2
  exact h2

theorem aligned_fee (k : Fin 3) (i : Fin 28) : tableRead Draw2754P.trueDirectFee k i ≤ alFee k i := by
  have h1 := (ChainBins.cell k (Nat.succ_pos i.val) (authorized _root_.Uniform2754.Small.Panel.allPages k i)).2
  have l : ChainBins.ledger (plan store) 16 k i = Load.unitCap k * expectation (i.val+1) (Event.width k)
      (fun r => (S9.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) :=
    ledger_plan_eq store S9.v S9.prices k i
  have h2 : tableRead Load.directFee k i ≤ repairRate k i + ChainBins.ledger (plan store) 16 k i := h1
  rw [l] at h2
  have e1 : tableRead Draw2754P.trueDirectFee k i ≤ tableRead Load.directFee k i :=
    avgMono (fun b => Draw2754P.trueDirectFee_le _)
  exact e1.trans h2

def qMeanS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alMean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alFee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagS (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then alDiag k i else Load.unitCap k * (D k i h).diagRoot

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
      exact aligned_mean k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeS
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact aligned_fee k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagS
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact cellDiag_aligned_main k i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.2

#print axioms aligned_mean
#print axioms aligned_fee
#print axioms tables_of_receipts_store
end
end Uniform2754.ChainDetailed
