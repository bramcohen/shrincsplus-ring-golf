import Uniform2752FinalPTopPoint36StoreLPB
import Uniform2752FinalPTopPoint36CellsTrueUA

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cStoreUA`: `witnessed_point2752_36cStoreLPB` (on main) with the two hypotheses `short` and `weak` (one key, one row per `k`) replaced by `hn : forall k i, n k i <= 2^41`:
`short` and `weak` are now produced inside (`witnessPinnedUA_of_comparison`, Uniform2752FinalPWitnessUA, from `cmp` by the schedule bounds `shortQuoteLP`, `weakScheduleLP`), and the window route is
`witnessed_point2752_at92CellsSTUA`. Adapted from `Uniform2752FinalPTopPoint36StoreLPB`; changes: those two hypotheses -> `hn`; the last argument is `witnessPinnedUA_of_comparison point2752 meanCapEnds_5713
end_smaller_5713 point2752_inScan (ledger_point2752LP ...) (shortWeak_interval ends_5713 point2752 point2752_inScan) ...`. Everything else (`A`, `D : CellDataB`, `total : a+dd <= 21150`, `hd : dd <= 1150`, `hm hr hh hcol hc`,
`cmp`, `hi`, `law`, `loss`, `top`) as in the adapted statement. The ledger is used only for `short_meanLP`, `cleanLP` inside the short and weak fields. Open inputs: as `witnessed_point2752_36cStoreLPB` minus `short`, `weak`,
plus `hn` (status (b): in the record route `n := fun _ _ => 0`). Joint satisfiability: not claimed.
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

theorem witnessed_point2752_36cStoreUA (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a dd : ℚ}
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (cmp : Comparison point2752 fail coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (law : Laws keys fail)
    (hn : ∀ k i, n k i ≤ 2^41)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at92CellsSTUA keys fail (fun k => amount k - gap k) Q actual Fpt36 validAtOff_point2752_36
    (Uniform2754.ChainDetailed.tables_of_receipts_storeB A D).1
    (Uniform2754.ChainDetailed.tables_of_receipts_storeB A D).2.1
    total hd hm hr hh (Uniform2754.ChainDetailed.quoteDiagSB A D)
    (fun _ => (Uniform2754.ChainDetailed.tables_of_receipts_storeB A D).2.2) c hcol
    (fun w => by rw [Fpt36_eq]; exact hc) low
    (witnessPinnedUA_of_comparison point2752 meanCapEnds_5713 end_smaller_5713 point2752_inScan
      (ledger_point2752LP (total.trans (by norm_num)) (hd.trans (by norm_num))
        (mean_cells (Uniform2754.ChainDetailed.tables_of_receipts_storeB A D).1 hm) (high_point2752_92 hh))
      (shortWeak_interval ends_5713 point2752 point2752_inScan)
      keys fail coin v adv n Q amount gap actual cmp low hi hn law loss top)

#print axioms witnessed_point2752_36cStoreUA
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
