import Uniform2754LedgerSecurity
import Uniform2754LightPackedComplete

/-! UNTESTED. The contest statement from the five owner obligations. `Physical.packed_route_batchedFit_from_five` gives
`Fits room` with `0 <= room + gain` from: `three` (`totalCost tripleRows <= batchedTargets.three`), `later` (the per-load
`CompleteInvoice.Paid` obligations for loads five and later), `incomplete` (`totalCost gapRows <= batchedTargets.gap`), `late`
(`Edge.late * 10^6 <= batchedTargets.late`), a `BankLoad.PackedPlan batchedTargets` (which carries the retained field) and the deep
bill bound. With `security_of_chain` this concludes `candidate.Security`: each premise is one owner result, so this is the statement
that closes the ledger path once those five land. `candidate` is the fixed candidate of `Alias29Images` (signature size 2755), so this is not a statement about a 2754 instance. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Short2755.Primary.RootGame.Alias29.External
open Contacts
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf

theorem security_of_five
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, CompleteInvoice.Paid i ticks)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  security_of_chain (packed_route_batchedFit_from_five three later incomplete late plan deep) ideal out fund kg red

#print axioms security_of_five
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
