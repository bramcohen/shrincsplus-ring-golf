import Uniform2752FinalPMarks
import Uniform2752FinalPAverage
import Uniform2752FinalPMeanCap
import Uniform2752FinalPInterval
import Uniform2754FinalPStrong
import Alias29ExternalLedger

/-! Statement and proofs; built by the lead before landing.

Parametric twin of `early` (`Uniform2754FinalRow.lean:37-46`): at any scan point `P : Alias29.U2754.DigestP.Point` the
early score of the trial satisfies `(trial ν (fun k => Spec.game (u k)) adv q (2^40) w).tape.ev (terminalCost (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).count.n w (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).earlyScore) <= q * PrefixMean.fee w`. The old
hypotheses `fit : Fits room` and `ok : 0 <= room + Draw2754.gain` (which produce `Ledger2754.unscaled fit ok`) are replaced by
the named hypothesis `L : External.Ledger actualLaw largeLaw a d`. `Spec` becomes `Spec P`; `Long.early_bound` becomes
`Long.early_bound P` (`Uniform2752FinalPMarks`), and the old `withMean ...` is routed through `scaledMeanS`
(`Uniform2752FinalPAverage`) with `S := Final2754P.scaled P` and the row cap `tighterMeanCapP E P hK w r h`
(`Uniform2752FinalPMeanCap`). `scaledMeanS` takes the unscaled `HeaderBound`, so the argument is `External.headerOK`
(`Alias29ExternalClose.lean:24`), not `Draw2754P.headerOK`.

Note on the bound consumed here (`tighterMeanCapP`): its row charge has only the flat `1/10^6`, where
`Uniform2754FinalMean.tighterMeanCap` has `ceiling r = (19200 r + 3200 r^2)/10^6`. The missing `19200 r/10^6` is the 2,754
chain's discarded direct-fee forecast: it is not paid here, because `finishMeanP` drops `a`, `total`, `hd`, `regular` and
fixes `z = reserve`. Whether the candidate's ledger gives `L` is the numeric bill of the candidate tables (a separate open
item); `Ledger2754.unscaled` (`Uniform2754FinalReserve.lean:8`) is the 2,754 instance of `L`, built from the fixed-scale
budget `Fits room` / `0 <= room + Draw2754.gain`.

The scan point `P` and the upper end `H` of the scan interval are PARAMETERS. The `K = 5713` instance is `early_5713`, which
instantiates `H := 5713` and discharges `MeanCapEnds 5713` by `meanCapEnds_5713`.

Named hypotheses:
- `E : MeanCapEnds H` and `hK : InScanH H P`, the acceptance interval (CandidateObligations items 1 and 15).
- `L : External.Ledger actualLaw largeLaw a d` (`a + d <= 22400`, `d <= 3200`, mean `<= 40000/10^6`, `reg`, `hc`, `nx`,
  `ny`, `localPrice`).
Literals that are not functions of `K`: `380688`, `2^40`, `40000`, `3200`, `10^6`, the row tables `tightTable`, `tightG`,
and the reference point `4379` inside `MeanCapEnds`.
Joint satisfiability: `MeanCapEnds 5713` is proved, and `L` is inhabited by `Ledger2754.unscaled` whenever a fixed-scale
`Fits room` with `0 <= room + Draw2754.gain` exists, so the hypotheses are inhabited at `H = 5713`. -/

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

theorem early {H : ℕ} (E : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).tape.ev (terminalCost (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).count.n w (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).earlyScore) ≤ q*PrefixMean.fee w :=
  Long.early_bound P q w ν u adv hK hw low edge hi
    (scaledMeanS ν (fun k => (u k).key) adv q w actualLaw largeLaw (Final2754P.scaled P) h low edge hw hi
      (tighterMeanCapP E P hK w r h) L.mean (by linarith only [L.hc, L.hd]) L.nx L.ny L.localPrice
      _root_.Short2755.Primary.RootGame.Alias29.External.headerOK)

/-- The `K = 5713` instance. -/
theorem early_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).tape.ev (terminalCost (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).count.n w (trial ν (fun k => Spec.game (u k)) adv q (2^40) w).earlyScore) ≤ q*PrefixMean.fee w :=
  early meanCapEnds_5713 P hK L ν u adv q w h low edge hw hi

#print axioms early
#print axioms early_5713
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
