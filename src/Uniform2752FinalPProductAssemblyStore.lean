import Uniform2752FinalPProductAssembly
import Uniform2752FinalPCellDiagAlignedMain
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
#print axioms aligned_mean
#print axioms aligned_fee
end
end Uniform2754.ChainDetailed
