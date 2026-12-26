import Uniform2752FinalPTopPoint36Rows
import Uniform2752FinalPPinnedCells

/-!
Statement and proofs; built by the lead before landing.

Statement first. The Rows final statement with the Plan replaced by per-cell tables (Uniform2752FinalPPinnedCells):
`witnessed_point2752_at92CellsS` (generic `Fo`, `cap`, `heavy`, `L`, witness `e : WitnessPinnedS ..`) and `witnessed_point2752_36cCells`
(cap 21150, heavy 1150, `Fpt36`, `L = 19573`; the witness given by its fields and the per-key row data with the price link, as in `witnessed_point2752_36cRows`):
`{qMean qFee : Rates}` with `cellMean : forall k i, tableRead Load.linearFee k i <= qMean k i`, `cellFee : forall k i, tableRead Load.directFee k i <= qFee k i`,
`hm : ratio point2752 * tableCost qMean <= 40000/10^6`, `hr : ratio point2752 * tableCost qFee + 30980811/151000000000000 <= a/10^6`, `hh` in the 92 form;
the `cellDiag` column (`quoteDiag`, `cellDiag`, `c`, `hcol`, `hc`) is unchanged. `Plan`, `Certified`, `quoteFirst`, `quoteOwners`, `repairRate` do not occur.

Adapted from Uniform2752FinalPTopPoint36S (`witnessed_point2752_at92S`) and Uniform2752FinalPTopPoint36Rows (`witnessed_point2752_36cRows`); changes: `cert`, `hm`, `hr` as above,
`mean_point2752 cert hm` / `regular_point2752 cert hr` become `mean_cells cellMean hm` / `regular_cells cellFee hr`. Open inputs: `hm hr hh`, `cellMean`, `cellFee`, `cellDiag`, the
column total, the witness fields and the per-key row data (all status (c)). Joint satisfiability: not claimed.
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

theorem witnessed_point2752_at92CellsS {cap heavy L : ℚ} (Fo : Row → ℚ)
    (hv : Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fo L cap heavy 40000)
    (hcap : cap ≤ 21423) (hheavy : heavy ≤ 1850)
    {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFee k i) (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : ∀ w : Row, c ≤ (Fo w * L)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinnedS keys fail pay Q actual point2752 6) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedOffAPinnedS keys fail pay Q actual point2752 meanCapEnds_5713 end_smaller_5713 point2752_inScan
    (ledger_point2752 (by norm_num) (total.trans hcap) (hd.trans hheavy) (mean_cells cellMean hm)
      (regular_cells cellFee hr) (high_point2752_92 hh))
    (shortWeak_interval ends_5713 point2752 point2752_inScan) Dpt Fo L cap heavy 40000
    (30980811/151000000000000 : ℚ) hv (by norm_num) total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag (fun w _ => hcol.trans (hc w))
    (mean_cells cellMean hm) (regular_cells cellFee hr) (high_point2752_92 hh)
    (fun u _ => Draw2754P.hF_point2752 u) low e

theorem witnessed_point2752_36cCells {qMean qFee : Reentry.Rates} {a dd : ℚ}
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
    (law : Laws keys fail)
    (short : ∀ k, strong (fail k) → Q-2 < 380688 →
      ∃ u, pay k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (data : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
      ∃ (J : Type) (_ : Fintype J) (Msg : Type) (_ : Fintype Msg) (_ : DecidableEq Msg)
        (ν : Law J) (u : J → Spec point2752) (adv : J → Adv Salt Msg Answer) (w : Row) (r : ℚ),
        (w,r) ∈ AllRows.rows ∧ (w.lo ≤ Q-2 ∨ w = tightG) ∧ w ∈ tightTable ∧ Q-2 ≤ w.hi ∧
        pay k ≤ Stopped.splitRisk ν (fun j => Spec.game (u j)) adv (Q-2))
    (weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (unit : ∀ k, ¬usable (fail k) → pay k ≤ 1)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at92CellsS keys fail pay Q actual Fpt36 validAtOff_point2752_36 (by norm_num) (by norm_num)
    cellMean cellFee total hd hm hr hh quoteDiag cellDiag c hcol (fun w => by rw [Fpt36_eq]; exact hc) low
    ⟨law, short,
      windowField_of_rows (fail := fail) (pay := pay) (Q := Q) point2752 meanCapEnds_5713 point2752_inScan
        (ledger_point2752 (by norm_num) (total.trans (by norm_num)) (hd.trans (by norm_num))
          (mean_cells cellMean hm) (regular_cells cellFee hr) (high_point2752_92 hh)) data,
      weak, unit, bridge⟩

#print axioms witnessed_point2752_at92CellsS
#print axioms witnessed_point2752_36cCells
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
