import Uniform2754LedgerSecurity
import Uniform2754ChainPhysicalInvoiceFit

/-! UNTESTED. The contest statement from the physical invoice route. `Physical.liveFit` gives `Fits room` with
`0 <= room + gain` from the five price inputs at the live targets (`Physical.Inputs (Prices.targets exactRows)`) and the deep
bill bound `largeBill (during deepRate) <= (1011982/1000)/10^6`. With `security_of_chain` this concludes `candidate.Security`;
the remaining premises are those two and the ones of `Ledger.security` (ideal, out, fund, kg, red). No `sorry`. -/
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

theorem security_of_live
    (h : Inputs (Prices.targets exactRows))
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  security_of_chain (liveFit h deep) ideal out fund kg red

#print axioms security_of_live
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
