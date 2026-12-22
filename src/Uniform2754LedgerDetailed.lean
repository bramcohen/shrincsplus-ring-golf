import Uniform2754LedgerSecurity
import Uniform2754FinalPooled

/-! UNTESTED. The contest statement from the pooled final route. `Strong2754.pooledDetailed` already proves
`Fits room` with `0 <= room + gain` with the low screening (`PairedLow.verified`) and the 26-load ledger discharged; its premises
are the policy replay, the price bound, the guide, the triple ledgers, the detailed checks, the retained, others and high
bills and the three numeric bounds. With `security_of_chain` this concludes `candidate.Security`, leaving only those premises and
those of `Ledger.security` (ideal, out, fund, kg, red). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Reentry Reentry.Ledger2754 Reentry.Ledger2754.ClosedHigh Contacts Batch
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open _root_.Alias29.Digest
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf

theorem securityDetailed {use : Fin 28 → Bool} {x y deep direct : ℚ}
    (ok : Policy.replayOK use)
    (price : Ledger2754.charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (a : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide a)
    (retained : tableCost (Ordinary2754.precisePrice a) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : 151/138*(x+y+123/1000+deep)+direct ≤ 1945384271/10^5)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security := by
  obtain ⟨room, fit, paid⟩ := pooledDetailed ok price guide ledger a checks retained others high oc dc pool
  exact security_of_fits fit paid ideal out fund kg red

#print axioms securityDetailed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
