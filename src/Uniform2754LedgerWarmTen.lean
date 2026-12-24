import Uniform2754LedgerSecurity
import Uniform2754ChainPhysicalInvoiceWarmTen

/-! UNTESTED. The contest statement at the warm targets (warm 958.920), the ones the pool actually allows. `Physical.warmTenFit` gives
`Fits room` with `0 <= room + gain` from `Physical.Inputs warmTargets` (gap 508.13, warm 958.920, late
`warmLateTicks / 2^20`) and the deep bill bound `largeBill (during deepRate) <= warmDeep / 10^6`, with `warmRoom`
checking the budget. With `security_of_chain` this concludes `candidate.Security`. This is the statement to prefer over
`security_of_live`, whose targets (gap 482) are below what the incomplete-invoice route proves. `candidate` is the fixed candidate of `Alias29Images` (signature size 2755), so this is not a statement about a 2754 instance. No `sorry`. -/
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

theorem security_of_warmTen
    (h : Inputs warmTargets)
    (deep : largeBill (during deepRate) ≤ warmDeep / 10^6)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  security_of_chain (warmTenFit h deep) ideal out fund kg red

#print axioms security_of_warmTen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
