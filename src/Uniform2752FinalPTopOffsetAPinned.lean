import Uniform2752FinalPJoin
import Uniform2752FinalPWitness
import Uniform2752FinalPInterval
import Uniform2752FinalPWitnessOffsetAPinned
import Uniform2752FinalPTopOffsetAdd
import Uniform2752FinalPFundedOffPoint
/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPTopOffsetA.lean` (on main; `witnessed_scanOffA`); changes: the final call `witnessedOffA` is replaced by `witnessedOffAPinned`
(`Uniform2752FinalPWitnessOffsetAPinned`), the window grid index type is `Whole`, the witness is `WitnessPinned`, and `mean`, `regular`, `high`, `quoteDiag`,
`cellDiag`, `diagL` are stated once over `actualGrid` / `actualHeavy` (`quoteDiag : Fin 3 → Fin 28 → ℚ` one table; `diagL : ∀ w : Row, ... ≤ (Fpt w*19573)/10^6`).
Namespace `Strong2754P`. `dptEntry` is imported from `Uniform2752FinalPTopOffsetAdd`, not restated.

Statement: `witnessed_scanOffAPinned` at `P = point2752` (K = 5713, `P.h = 197`) with the funding data of `validAtOff_point2752`:
`D := Dpt`, `Fo := Fpt` (`= 28/100`), `L := 19573`, `cap := 21423`, `heavy := 1850`, `lin := 40000`, `hv := validAtOff_point2752`; `hdPos`, `hdb` from `dptEntry` and
`cutoff_point2752`; `F : ShortWeak P d B` is `shortWeak_interval E P hK`. The binders `H`, `E`, `hE`, `hS`, `hK` are kept (a later file plugs 5713).

The pin is the point: with free window fields, `high` for every window is unsatisfiable (a window with `c.f` raised on `29 ≤ j ≤ 98` keeps `Charges` and
`HighLaw` valid and makes `pooledCost` unbounded). `Pinned` fixes only `g` and `c`; it is an obligation on the producer of the `WitnessPinned` (the attack must
yield a window at `g = actualGrid`, `c = actualHeavy`), not proved here. `hF`, `hdPos`, `hdb` stay over every window; `hF` is a separate open check.

Literals that stay: `6`, `28688/10000`, `380688`, `2^127`, and the funding data `19573`, `21423`, `1850`, `40000`, `28/100`.

Named hypotheses and 5713 status:
(a) none new;
(b) `hK : InScanH H point2752` (acceptance interval, CandidateObligations items 1 and 15; `InScan5713`), `E : Ends H` (`ends_5713`),
    `hS : EndSmaller H` (`end_smaller_5713`), `hE : MeanCapEnds H` (`meanCapEnds_5713`), `quoteDiag` (consumer data);
(c) open: `Lg : External.Ledger actualLaw largeLaw aL dL`, `R0`, `total`, `hd`, `mean`, `regular`, `high`, `hF`, `cellDiag`, `diagL`
    (84-cell check, 2,137 against `F*L` = 5,480 for `F` 28/100, `L` 19573). The funding check `hv` is `validAtOff_point2752`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `hv` is a closed literal; `quoteDiag` := the cell mean of `ordDiag` on `actualGrid` (`cellDiag` is `le_rfl`) and `diagL` holds when the table cost is
at most `Fpt w*19573/10^6` (2,137 against 5,480 at the candidate); the rest as in `witnessed_scanOffA` with `InScanH 5713 point2752` proved. The statement is not vacuous
provided the producer pins (the fixed-row window of `Uniform2752FinalPFixedRow` is at `actualGrid`, `actualHeavy`).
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
open Draw2754P.FundedOffPoint

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_scanOffAPinned {H : ℕ} (E : Ends H) (hE : MeanCapEnds H)
    (hS : EndSmaller H) (hK : InScanH H point2752) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    (R : ℚ) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (diagL : ∀ w : Row, 380688 ≤ Q-2 →
      Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ (Fpt w*19573)/10^6)
    (mean : Draw2754P.ratio point2752*actualGrid.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : Draw2754P.ratio point2752*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio point2752*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window point2752 Whole I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw point2752 (u.m k) (u.carry k)) (Draw2754P.readHeader point2752 (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedOffAPinned keys fail pay Q actual point2752 hE hS hK Lg (shortWeak_interval E point2752 hK) Dpt Fpt
    19573 21423 1850 40000 R validAtOff_point2752 R0 total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag diagL mean regular high hF low e

#print axioms witnessed_scanOffAPinned
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
