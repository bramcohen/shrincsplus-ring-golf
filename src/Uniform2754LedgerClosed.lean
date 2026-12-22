import Uniform2754LedgerSecurity
import Uniform2754ChainDetailedSeal

/-! UNTESTED. The contest statement from the detailed chain. `ChainDetailed.closed` gives `Fits room` with
`0 <= room + gain` from a blob `blob` with `Catalog blob`, `Certified blob _root_.Uniform2754.ChainCompact.Page.Dataset.store`, the screened prices
`ClosedHigh.Screened lo hi` and the three numeric bounds `lo <= 4980`, `hi <= 2731`, `lo + hi <= 62378397285/10^7`; with
`security_of_chain` this concludes `candidate.Security`. The premises left are exactly: the blob and its two certificates,
the screened prices, the three bounds, and the premises of `Ledger.security` (ideal, out, fund, kg, red). No `sorry`. -/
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

theorem security_of_closed {blob : _} {lo hi : ℚ}
    (cat : _root_.Uniform2754.ChainDetailed.Catalog blob)
    (ok : _root_.Uniform2754.ChainDetailed.Certified blob _root_.Uniform2754.ChainCompact.Page.Dataset.store)
    (h : Reentry.Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : lo+hi ≤ 62378397285/10^7) (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  security_of_chain (_root_.Uniform2754.ChainDetailed.closed cat ok h low high pool) ideal out fund kg red

#print axioms security_of_closed
end
end Short2755.Primary.RootGame.Alias29.External
