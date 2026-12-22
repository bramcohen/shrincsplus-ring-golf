import Uniform2754LedgerSecurity
import Uniform2754SmallPanelComplete

/-! UNTESTED. The contest statement from the complete panel. `Uniform2754.Small.Panel.allPagesFit` gives `Fits room` with
`0 <= room + gain` from the screened prices alone (`ClosedHigh.Screened lo hi`, `hi <= 273258277/10^5`,
`lo + hi <= 62378397285/10^7`), with the blob certificates already supplied by `pendingPaid`. With `security_of_chain` this
concludes `candidate.Security`; the remaining premises are the screened prices, the two bounds and those of `Ledger.security`
(ideal, out, fund, kg, red). `candidate` is the fixed candidate of `Alias29Images` (signature size 2755), so this is not a statement about a 2754 instance. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.External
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

theorem security_of_panel {lo hi : ℚ}
    (screened : Reentry.Ledger2754.ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  security_of_chain (_root_.Uniform2754.Small.Panel.allPagesFit screened high pool) ideal out fund kg red

#print axioms security_of_panel
end
end Short2755.Primary.RootGame.Alias29.External
