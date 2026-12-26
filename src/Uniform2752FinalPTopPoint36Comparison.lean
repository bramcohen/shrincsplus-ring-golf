import Uniform2752FinalPWitnessFromComparison
import Uniform2752FinalPTopPoint36Cells

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cComparison`: `witnessed_point2752_36cCells` with the abstract witness and the per-key row data replaced by an accounting
`c : Comparison point2752 fail coin v adv n Q amount gap` (Uniform2752FinalPAveraged) and `hi : Q-2 <= 2^127`; the payment of the witness is `pay := fun k => amount k - gap k`.
Remaining witness fields as hypotheses: `law : Laws keys fail`, `short`, `weak` (as in `witnessPinnedS_of_comparison`), and the two scalars `loss : expectedValue keys gap <=
ofReal ((Q-2)*perAction)` and `top : actual <= 1/2^132 + biasFactor * expectedValue keys amount` (the hypotheses of `underAverage`); `unit`, `bridge` and the pinned window
field are derived (Uniform2752FinalPWitnessFromComparison). The cell tables `qMean qFee`, `cellMean`, `cellFee`, `hm`, `hr`, `hh`, the `cellDiag` column, `total`, `hd`, `low` are
as in `witnessed_point2752_36cCells`; `Plan`, `Certified`, the per-key row data and the price link are no longer hypotheses.
Which fields of `Comparison` are open inputs on main: `main`, `rare`, `other` are all hypotheses (of `underAverage` too); nothing on main produces them: they are the accounting that
the attack's payment is bounded by the posted-game cost averaged over `coin k` plus `gap k`. The averaged route assumes them and discharges what follows (`strongSchedule`,
`weakSchedule`). `weak` stays separate: `c.rare` is an average over `coin k`, while the witness field asks for a single tape and `weakBill`.

Adapted from Uniform2752FinalPTopPoint36Cells (`witnessed_point2752_36cCells`) and Uniform2752FinalPWitnessFromComparison. Open inputs: as listed there, plus `c`, `law`, `short`,
`weak`, `loss`, `top`. Joint satisfiability: not claimed.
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

variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input point2752) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparison {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFee k i)
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (cmp : Comparison point2752 fail coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (law : Laws keys fail)
    (short : ∀ k, strong (fail k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at92CellsS keys fail (fun k => amount k - gap k) Q actual Fpt36 validAtOff_point2752_36
    (by norm_num) (by norm_num) cellMean cellFee total hd hm hr hh quoteDiag cellDiag c hcol
    (fun w => by rw [Fpt36_eq]; exact hc) low
    (witnessPinnedS_of_comparison point2752 keys fail coin v adv n Q amount gap actual meanCapEnds_5713
      point2752_inScan
      (ledger_point2752 (by norm_num) (total.trans (by norm_num)) (hd.trans (by norm_num))
        (mean_cells cellMean hm) (regular_cells cellFee hr) (high_point2752_92 hh))
      cmp hi law short weak loss top)

#print axioms witnessed_point2752_36cComparison
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
