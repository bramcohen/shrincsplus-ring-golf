import Uniform2752FinalPTopPoint36Comparison
import Uniform2752FinalPTopPoint36CellsTrue

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPTopPoint36Comparison.lean` (on main): `witnessed_point2752_36cComparison`. The landed statement that used `Load.directFee` is that theorem
(through `witnessed_point2752_at92CellsS`: `cellFee : tableRead Load.directFee k i <= qFee k i`, and `regular_cells`, `ledger_point2752`). The new
`witnessed_point2752_36cComparisonTrue` replaces it by `witnessed_point2752_at92CellsST` (Uniform2752FinalPTopPoint36CellsTrue): the window route's `cellFee` is on
`Draw2754P.trueDirectFee` (with `hr`, `total : a+dd <= 21150`, `hd : dd <= 1150`); the ledger keeps the landed loose bound with its own table and total:
`cellFeeL : tableRead Load.directFee k i <= qFeeL k i`, `hrL : ratio point2752 * tableCost qFeeL + 30980811/151000000000000 <= aL/10^6`, `totalL : aL+dd <= 21423`.
Everything else (the column, `cmp : Comparison point2752 ..`, `hi`, `law`, `short`, `weak`, `loss`, `top`) and the conclusion are unchanged.
Open inputs: both fee tables, `hm`, `hh`, the column, and the same `cmp`, `law`, `short`, `weak`, `loss`, `top` (the three fields of `Comparison` are hypotheses on main).
Joint satisfiability: not claimed.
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

theorem witnessed_point2752_36cComparisonTrue {qMean qFee qFeeL : Reentry.Rates} {a aL dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Draw2754P.trueDirectFee k i ≤ qFee k i)
    (cellFeeL : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFeeL k i)
    (total : a+dd ≤ 21150) (totalL : aL+dd ≤ 21423) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hrL : Draw2754P.ratio point2752 * tableCost qFeeL +
      (30980811/151000000000000 : ℚ) ≤ aL/10^6)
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
  witnessed_point2752_at92CellsST keys fail (fun k => amount k - gap k) Q actual Fpt36 validAtOff_point2752_36
    (by norm_num) cellMean cellFee cellFeeL total totalL hd hm hr hrL hh quoteDiag cellDiag c hcol
    (fun w => by rw [Fpt36_eq]; exact hc) low
    (witnessPinnedS_of_comparison point2752 keys fail coin v adv n Q amount gap actual meanCapEnds_5713
      point2752_inScan
      (ledger_point2752 (by norm_num) totalL (hd.trans (by norm_num))
        (mean_cells cellMean hm) (regular_cells cellFeeL hrL) (high_point2752_92 hh))
      cmp hi law short weak loss top)

#print axioms witnessed_point2752_36cComparisonTrue
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
