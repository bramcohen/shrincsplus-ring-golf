import Uniform2752FinalPJoin
import Uniform2752FinalPWitness
import Uniform2752FinalPInterval
/-!
Statement and proofs; built by the lead before landing.

Adapted from oldwork `Uniform2754FinalPTop.lean`; changes: (1) the old hypotheses `InScan P` and `WindowBudget2 P L M B'` are replaced
by the named hypotheses below (`hK : InScanH H P`, `hS : EndSmaller H`, `E : Ends H`, `hE : MeanCapEnds H`, `L`, `hv`, `R0`, `total`, `hd`,
`mean`, `regular`, `high`, `hF`); (2) `assembleP`/`EvidenceP` become `Strong2754P.assemble`/`Evidence` of `Uniform2752FinalPJoin`, and
`witnessedP`/`WitnessP` become `Strong2754P.witnessed`/`Witness` of `Uniform2752FinalPWitness`; (3) `shortWeak_interval P hK`
becomes `Final2754P.Interval.shortWeak_interval E P hK` (it now takes `E : Ends H`) and gives `ShortWeak P 6 (28688/10000)`, so
`d = 6` and `B = 28688/10000` as in the old file; (4) the old `Strong2754P.rawAux_of_budget` is no longer used: `witnessed` has no
`RawAux` input; (5) the types of the window are `Draw2754P.Window P G I J (Q-2) p` (extra grid index type `G`), so the variables are
`{K G I J : Type}`; (6) the namespace is `Strong2754P` (that of `Join` and `Witness`) and the declarations are named `assemble_scan`
and `witnessed_scan` as before. The conclusion is the old one, `actual <= ENNReal.ofReal (Q*(1/2^127))`, for `3 <= Q`.

Statements:
* `assemble_scan`: for every `P` with `InScanH H P`, evidence `Evidence keys fail pay Q actual P 6 G I J` and the named
  hypotheses, `actual <= ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ)`;
* `witnessed_scan`: the same from `Witness keys fail pay Q actual P 6 G I J` (witnessed form), which additionally takes `hE`, `L`.

Constants that became functions of `P`: everything inside `Evidence`/`Witness`/`Window` (scan count, acceptance, scale). Literals that
stay: `6` and `28688/10000` (constants of `ShortWeak`, from `shortWeak_interval`), `380688`, `2^127`.

Named hypotheses, the running list (same names as `Uniform2752FinalPJoin`, `Uniform2752FinalPWitness`, `Uniform2752FinalPSchedule`),
with the 5713 status:
* `hK : InScanH H P`, the acceptance interval (CandidateObligations items 1 and 15), `H` a parameter: (b) `InScan5713`;
* `E : Final2754P.Interval.Ends H`: (b) `ends_5713` (it is the input of `shortWeak_interval`);
* `hS : EndSmaller H` (both theorems): (b) `end_smaller_5713`;
* `hE : MeanCapEnds H` and `L : External.Ledger actualLaw largeLaw aL dL` (`witnessed_scan` only, consumed by `clean`, `short_mean`):
  `hE` (b) `meanCapEnds_5713`, `L` (c) the numeric bill of the candidate's ledger;
* `cap heavy lin R`, `hv : Draw2754P.Funded.ValidAt P cap heavy lin`: (c) nine-row numeric check at `K = 5713`; `R0 : 0 <= R`;
  `total : a+dd <= cap`, `hd : dd <= heavy`; for every window `mean`, `regular`, `high`, `hF` (the ledger inequalities and the header
  forecast of `Draw2754P.Window.bound`): (c).
`F : ShortWeak P d B` is not a hypothesis here: it is `shortWeak_interval E P hK` with `d = 6`, `B = 28688/10000`.
None of the hypotheses is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities, whether `ValidAt` holds at
`K = 5713` and whether `hF` holds are separate open numeric items. The 2,754 instances are the old `Ledger2754.unscaled` (`L`),
`reprice` (`total`, `hd`, `mean`, `regular`, `high`), `Funded.valid` (`hv`) at `cap = 22451`, `heavy = 3200`, `lin = 40000`. No
`_5713` corollary is stated: `L`, `hv`, `total`, `hd`, `mean`, `regular`, `high`, `hF` are not discharged by an existing `_5713` lemma
(`hK`, `E`, `hS`, `hE` alone reduce to `InScan5713`, `ends_5713`, `end_smaller_5713`, `meanCapEnds_5713`).

Joint satisfiability: `Ends 5713`, `EndSmaller 5713`, `MeanCapEnds 5713` are proved and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`;
at `K = 4379` the remaining hypotheses are the outputs of `Ledger2754.unscaled`, `reprice`, `Funded.valid` and the old header forecast.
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

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem assemble_scan (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (E : Ends H) (hS : EndSmaller H)
    (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Evidence keys fail pay Q actual P 6 G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  assemble keys fail pay Q actual P hS hK (shortWeak_interval E P hK) cap heavy lin R hv R0 total hd
    mean regular high hF low e

theorem witnessed_scan (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (E : Ends H) (hE : MeanCapEnds H)
    (hS : EndSmaller H) (hK : InScanH H P) {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual P 6 G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed keys fail pay Q actual P hE hS hK L (shortWeak_interval E P hK) cap heavy lin R hv R0 total hd
    mean regular high hF low e

#print axioms assemble_scan
#print axioms witnessed_scan
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
