import Uniform2752FinalPLedgerPoint2752LP
import Uniform2752FinalPTopPoint36CellsTrue
import Uniform2752FinalPWitnessOffsetAPinnedSTrueLP

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPTopPoint36CellsTrue` (on main): `witnessed_point2752_at92CellsST`; changes: the ledger is `External.LedgerP` (`ledger_point2752LP`, no `reg`), so the loose-fee inputs
`qFeeL`, `cellFeeL`, `hrL`, `totalL`, `aL` disappear; a hypothesis `hcap : cap <= 22400` (the ledger pool) replaces `totalL`; the window route is `witnessedOffAPinnedSTLP` with the true fee as before.
Renamed `witnessed_point2752_at92CellsSTLP`. All other hypotheses and the conclusion are unchanged. Open inputs: the two tables `qMean`, `qFee`, `hm`, `hr`, `hh`, the column, the witness `e`.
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

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_point2752_at92CellsSTLP {cap heavy L : ℚ} (Fo : Row → ℚ)
    (hv : Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fo L cap heavy 40000)
    (hheavy : heavy ≤ 1850) (hcap : cap ≤ 22400)
    {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Draw2754P.trueDirectFee k i ≤ qFee k i)
    (total : a+dd ≤ cap) (hd : dd ≤ heavy)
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
  witnessedOffAPinnedSTLP keys fail pay Q actual point2752 meanCapEnds_5713 end_smaller_5713 point2752_inScan
    (ledger_point2752LP (total.trans hcap) (hd.trans (hheavy.trans (by norm_num))) (mean_cells cellMean hm)
      (high_point2752_92 hh))
    (shortWeak_interval ends_5713 point2752 point2752_inScan) Dpt Fo L cap heavy 40000
    (30980811/151000000000000 : ℚ) hv (by norm_num) total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag (fun w _ => hcol.trans (hc w))
    (mean_cells cellMean hm) (regular_cellsT cellFee hr) (high_point2752_92 hh)
    (fun u _ => Draw2754P.hF_point2752 u) low e

#print axioms witnessed_point2752_at92CellsSTLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
