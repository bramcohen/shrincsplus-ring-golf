import Uniform2754LedgerFive
import Uniform2754LightWitnessSubmission
import Uniform2754LightPackedComplete

/-! UNTESTED. The generic submission security statement at the strongest concrete budget route. `Final2754.security_of_witnesses`
(for any submission `sub` and its programs `ideal`, from a budget `exists room, Fits room and 0 <= room + gain`, the output and
call comparisons, the keygen count and an event witness for every adversary) is applied to the budget of
`packed_route_batchedFit_from_five`, so its premises are the six owner results of `LedgerFive` and the witnesses of the generic
route. No fixed candidate is involved. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Short2755.Primary.RootGame.Alias29.External
open Contacts
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf

theorem security_of_five_submission (sub : Submission) (ideal : Programs sub.sizes)
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (later : ∀ i : Fin 25, 0 < i.val → ∃ ticks, CompleteInvoice.Paid i ticks)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6)
    (out : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (events : ∀ (player : Adversary sub.sizes) (Q : ℕ), 3 ≤ Q → Q ≤ 2^127 →
      Nonempty (Final2754.EventWitness Q
        (Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment ideal player]))) :
    sub.Security :=
  Final2754.security_of_witnesses sub ideal
    (packed_route_batchedFit_from_five three later incomplete late plan deep) out fund kg events

#print axioms security_of_five_submission
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
