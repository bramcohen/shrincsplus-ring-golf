import Uniform2752FinalPTopOffsetAPinned
import Uniform2752FinalPHeaderWindows
import Uniform2752FinalPInterval
import Uniform2752FinalPMeanCap
import Uniform2752FinalPWeak
import Uniform2752FinalPPoint2752

/-!
Statement and proofs; built by the lead before landing.

New small file (no old counterpart): the instance of `witnessed_scanOffAPinned` (Uniform2752FinalPTopOffsetAPinned.lean, on main) at `H := 5713`.
The structural premises are plugged in by landed theorems: `E := ends_5713` (Uniform2752FinalPInterval), `hE := meanCapEnds_5713`
(Uniform2752FinalPMeanCap), `hS := end_smaller_5713` (Uniform2752FinalPWeak), `hK := point2752_inScan` (Uniform2752FinalPPoint2752).
The reserve is `R := 30980811/151000000000000` (`= (5713/4379)*(157263/10^12)`, the bound of `forecast_5713`) with `R0 := by norm_num`, and
`hF := fun u _ => hF_point2752 u` (Uniform2752FinalPHeaderWindows: the header forecast holds for every window at `point2752`, from `u.entry`).
Changes against `witnessed_scanOffAPinned`: the binders `H E hE hS hK R R0 hF` are removed and `R` is the literal above in `regular`;
every other hypothesis and the conclusion are unchanged. The proof is the single application of `witnessed_scanOffAPinned`.
Namespace and opens are those of `Uniform2752FinalPTopOffsetA5713` (`Strong2754P`).

Open inputs left: `Lg` (ledger), `quoteDiag`, `cellDiag`, `diagL`, `mean`, `regular`, `high`, `total`, `hd`, `low`, `e` (the pinned witness).
`mean`, `regular`, `high` are supplied by `mean_point2752`, `regular_point2752`, `high_point2752` (Uniform2752FinalPPinnedBounds) from the three
scaled table totals; `diagL` by `diagL_point2752` (Uniform2752FinalPDiagColumn) from the column total `c`.

5713 status of the named hypotheses: (a) finite evaluation / arithmetic: `total`, `hd`, `low`; (b) follow from landed modules: the four structural
premises and `hF` (now plugged in), `mean`, `regular`, `high`, `diagL` given the table totals; (c) need math not on main: `Lg`, `cellDiag`,
the table and column totals. The acceptance interval (CandidateObligations items 1 and 15) is `InScanH 5713 point2752`, `point2752_inScan`.

Joint satisfiability: as `witnessed_scanOffAPinned` (the structural premises and `hF` are theorems at K = 5713; `R0` holds). The statement is not vacuous
provided the producer pins the window (`g = actualGrid`, `c = actualHeavy`), as there.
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

theorem witnessed_scanOffAPinned5713 {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    {a dd : ℚ} (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (diagL : ∀ w : Row, 380688 ≤ Q-2 →
      Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ (Fpt w*19573)/10^6)
    (mean : Draw2754P.ratio point2752*actualGrid.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : Draw2754P.ratio point2752*actualGrid.sumFee Load.directFee + (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (high : Draw2754P.ratio point2752*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_scanOffAPinned keys fail pay Q actual ends_5713 meanCapEnds_5713 end_smaller_5713 point2752_inScan Lg
    (30980811/151000000000000 : ℚ) (by norm_num) total hd quoteDiag cellDiag diagL mean regular high
    (fun u _ => Draw2754P.hF_point2752 u) low e

#print axioms witnessed_scanOffAPinned5713
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
