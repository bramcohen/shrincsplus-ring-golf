import Uniform2752FinalPTopOffsetA
import Uniform2752FinalPInterval
import Uniform2752FinalPMeanCap
import Uniform2752FinalPWeak
import Uniform2752FinalPPoint2752

/-!
Statement and proofs; built by the lead before landing.

New small file (no old counterpart): the instance of `witnessed_scanOffA` (Uniform2752FinalPTopOffsetA.lean, on main) at `H := 5713`
with the four structural premises plugged in by landed theorems: `E := ends_5713` (Uniform2752FinalPInterval), `hE := meanCapEnds_5713`
(Uniform2752FinalPMeanCap), `hS := end_smaller_5713` (Uniform2752FinalPWeak), `hK := point2752_inScan` (Uniform2752FinalPPoint2752).
Changes against `witnessed_scanOffA`: the binders `{H} E hE hS hK` are removed; every other hypothesis and the conclusion are unchanged,
and the proof is the single application of `witnessed_scanOffA`. So the statement has only the real open inputs left:
`Lg` (ledger), `quoteDiag`, `cellDiag`, `diagL` (the table check, `diagL_point2752` supplies it from the column total),
`mean`, `regular`, `high`, `hF`, `total`, `hd`, `R0`, `low`, `e`.

5713 status of the named hypotheses: (a) finite evaluation / arithmetic: `total`, `hd`, `R0`, `low`; (b) follow from landed modules:
the four structural premises (now plugged in), `diagL` given the column total (`diagL_point2752`); (c) need math not on main: `cellDiag`,
the column total, `hF`, `Lg`, `mean`, `regular`, `high`.

Joint satisfiability: as `witnessed_scanOffA` (the structural premises are theorems at K = 5713; the rest as there). -/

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

theorem witnessed_scanOffA5713 {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    (R : ℚ) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (quoteDiag : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ k i, (u.g.dist k i).ev (fun b => Draw2754P.ordDiag (u.g.cell k i b)) ≤ quoteDiag u k i)
    (diagL : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752 * Reentry.tableCost (quoteDiag u) ≤ (Fpt u.row*19573)/10^6)
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw point2752 (u.m k) (u.carry k)) (Draw2754P.readHeader point2752 (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual point2752 6 G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_scanOffA keys fail pay Q actual ends_5713 meanCapEnds_5713 end_smaller_5713 point2752_inScan Lg R R0 total hd
    quoteDiag cellDiag diagL mean regular high hF low e

#print axioms witnessed_scanOffA5713
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
