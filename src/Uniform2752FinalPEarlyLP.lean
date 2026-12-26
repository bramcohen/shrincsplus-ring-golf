import Uniform2752FinalPLedgerP
import Uniform2752FinalPEarly
import Uniform2752FinalPMarks
import Uniform2752FinalPAverage
import Uniform2752FinalPMeanCap
import Uniform2752FinalPInterval
import Uniform2754FinalPStrong
import Alias29ExternalLedger

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPEarly` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `early`→`earlyLP`. Statements and proofs are otherwise those of the landed file (they use only
`L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice`). Joint satisfiability: as the landed statement; `External.Ledger.toP` gives a `LedgerP` from any `External.Ledger`.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
theorem earlyLP {H : ℕ} (E : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.LedgerP actualLaw largeLaw a d)
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).tape.ev (terminalCost (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).count.n w (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).earlyScore) ≤ q*PrefixMean.fee w :=
  Long.early_bound P q w ν u adv hK hw low edge hi
    (scaledMeanS ν (fun k => (u k).key) adv q w actualLaw largeLaw (Final2754P.scaled P) h low edge hw hi
      (tighterMeanCapP E P hK w r h) L.mean (by linarith only [L.hc, L.hd]) L.nx L.ny L.localPrice
      _root_.Short2755.Primary.RootGame.Alias29.External.headerOK)

#print axioms earlyLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
