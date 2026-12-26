import Uniform2752FinalPWitnessOffsetAPinnedS
import Uniform2752FinalPPinnedBounds92

/-!
Statement and proofs; built by the lead before landing.

Statement first. The two final statements of Uniform2752FinalPPinnedBounds92 over the sigma-form witness:
`witnessed_point2752_at92S` (`witnessed_point2752_at92` with `e : WitnessPinnedS keys fail pay Q actual point2752 6`, no `{I J}` parameters) and
`witnessed_point2752_36cS` (the instance at `Fpt36`, cap 21150, heavy 1150, `L = 19573`, `hh` in the 92 form).
Adapted from Uniform2752FinalPPinnedBounds92 (`witnessed_point2752_at92`, `witnessed_point2752_36c`); changes: `witnessedOffAPinned` is replaced by
`witnessedOffAPinnedS` (Uniform2752FinalPWitnessOffsetAPinnedS), the witness is `WitnessPinnedS`; nothing else. Hypotheses, 5713 status and joint
satisfiability as in those theorems (the open inputs: `hm hr hh`, `cellDiag`, the column total `c`, and now the witness `e`).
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

theorem witnessed_point2752_at92S {cap heavy L : ℚ} (Fo : Row → ℚ)
    (hv : Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fo L cap heavy 40000)
    (hcap : cap ≤ 21423) (hheavy : heavy ≤ 1850)
    {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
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
    (ledger_point2752 (by norm_num) (total.trans hcap) (hd.trans hheavy) (mean_point2752 cert hm)
      (regular_point2752 cert hr) (high_point2752_92 hh))
    (shortWeak_interval ends_5713 point2752 point2752_inScan) Dpt Fo L cap heavy 40000
    (30980811/151000000000000 : ℚ) hv (by norm_num) total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag (fun w _ => hcol.trans (hc w))
    (mean_point2752 cert hm) (regular_point2752 cert hr) (high_point2752_92 hh)
    (fun u _ => Draw2754P.hF_point2752 u) low e

theorem witnessed_point2752_36cS {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ}
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinnedS keys fail pay Q actual point2752 6) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at92S keys fail pay Q actual Fpt36 validAtOff_point2752_36 (by norm_num) (by norm_num)
    cert total hd hm hr hh quoteDiag cellDiag c hcol (fun w => by rw [Fpt36_eq]; exact hc) low e

#print axioms witnessed_point2752_at92S
#print axioms witnessed_point2752_36cS
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
