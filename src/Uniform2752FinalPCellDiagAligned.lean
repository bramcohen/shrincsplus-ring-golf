import Uniform2752FinalPCellDiagFirst
import Uniform2754ChainDetailedLedger

/-!
Statement and proofs; built by the lead before landing.

Statement first. The aligned-cell `cellDiag` along the `ChainBins` receipt route (the `Reentry.Plan` route is not available: `Certified` of the plan store does not typecheck).
(1) In namespace `Reentry`: `cellDiag_bins (P : ChainBins.Plan) (k : Fin 3) (i : Fin 28) (r : ChainBins.Receipt (Event.width k) (P k i)) :
(actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <= ChainBins.ledger P 0 k i / 2`.
(2) In namespace `Uniform2754.ChainDetailed`: `ledger_plan_eq (a : Archive) (v : Prices) (e : Match a v 0) (k : Fin 3) (i : Fin 28) :
ChainBins.ledger (plan a) 0 k i = Load.unitCap k * expectation (i.val+1) (Event.width k) (fun r => (v (Event.width k) (i.val+1) r : Q) / ChainGuard.U)`.
(3) `cellDiag_aligned (a) (v) (ok : Checks a) (e : Match a v 0) (k) (i) : (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) <=
Load.unitCap k * expectation (i.val+1) (Event.width k) (fun r => (v (Event.width k) (i.val+1) r : Q)/ChainGuard.U) / 2`
(the `Receipt` is `authorized ok k i`), and its instance `cellDiag_aligned_store (ok : Checks store) (k) (i)` at `a := store`, `v := Mean.v`, `e := fun k i r hr => Mean.aligned k i r hr`
(the pages certificate `ok` is supplied by `Small.Panel.allPages`, as in the receipt route; it stays a hypothesis here).
So `quoteDiag k i := Load.unitCap k * expectation (i+1) (Event.width k) (fun r => (Mean.v .. r : Q)/ChainGuard.U) / 2` satisfies `cellDiag` on every cell where the
receipt holds; the 44 aligned cells use these index-zero entries, the Product cells keep their own table (combine with `cellDiag_mix`).

Adapted from Uniform2752FinalPCellDiagFirst (`cellDiag_first`: `firstAggregate` is replaced by `ChainBins.mean`, same `lineAt`) and the body of `sumEq`
(Uniform2754ChainDetailedPages 57-70) for the identity. Excluded tables (`store`, `Mean.v`) are staged in the build. Untested: the `congr 1` after `unfold expectation`
in `ledger_plan_eq` (copied from `sumEq`, whose goal had the same shape). Joint satisfiability: `Checks store` and `Match store Mean.v 0` are the hypotheses of the landed
`ChainDetailed.mean`, so they hold together.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem cellDiag_bins (P : ChainBins.Plan) (k : Fin 3) (i : Fin 28)
    (r : ChainBins.Receipt (Event.width k) (P k i)) :
    (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      ChainBins.ledger P 0 k i / 2 := by
  let n := i.val+1
  let : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  have a := ChainBins.mean k r
  rw [cellMean k i (fun p => Draw2754P.ordDiag p)]
  have step : avg (fun b : Build k n => Draw2754P.ordDiag (physical k (Nat.succ_pos i.val) b)) ≤
      avg (fun b : Build k n => lineAt k b.1 b.2.1 / 2) :=
    avgMono fun b => ordDiag_le_half (physical k (Nat.succ_pos i.val) b)
  have half : avg (fun b : Build k n => lineAt k b.1 b.2.1 / 2) =
      avg (fun b : Build k n => lineAt k b.1 b.2.1) / 2 := by
    unfold avg
    rw [← sum_div]
    ring
  have line : avg (fun b : Build k n => lineAt k b.1 b.2.1) ≤ ChainBins.ledger P 0 k i := by
    have e : avg (fun b : Build k n => lineAt k b.1 b.2.1) =
        avg (fun a : (Fin n → Core k) => avg (lineAt k a)) := by
      simp_rw [avgProd,avgConst]
    rw [e]
    exact a
  linarith

#print axioms cellDiag_bins
end
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

theorem ledger_plan_eq (a : Archive) (v : Prices) {j : ℕ} (e : Match a v j) (k : Fin 3) (i : Fin 28) :
    ChainBins.ledger (plan a) j k i = Load.unitCap k * expectation (i.val+1) (Event.width k)
      (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) := by
  dsimp only [ChainBins.ledger,plan]
  rw [exactRate,Fintype.card_fin]
  apply congrArg (Load.unitCap k * ·)
  unfold expectation
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [initialEq,e k i r (Nat.lt_succ_iff.mp (mem_range.mp hr))]

theorem cellDiag_aligned (a : Archive) (v : Prices) (ok : Checks a) (e : Match a v 0) (k : Fin 3) (i : Fin 28) :
    (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      Load.unitCap k * expectation (i.val+1) (Event.width k)
        (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) / 2 := by
  have h := cellDiag_bins (plan a) k i (authorized ok k i)
  rw [ledger_plan_eq a v e k i] at h
  exact h

theorem cellDiag_aligned_store (ok : Checks store) (k : Fin 3) (i : Fin 28) :
    (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤
      Load.unitCap k * expectation (i.val+1) (Event.width k)
        (fun r => (Mean.v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U) / 2 :=
  cellDiag_aligned store Mean.v ok (fun k i r hr => Mean.aligned k i r hr) k i

#print axioms ledger_plan_eq
#print axioms cellDiag_aligned
#print axioms cellDiag_aligned_store
end Uniform2754.ChainDetailed
