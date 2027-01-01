import Uniform2752FinalPTopPoint36Comparison
import Uniform2752FinalPTopPoint36CellsTrueLP
import Uniform2752FinalPWitnessFromComparisonLP
import ProductScalarStore2752

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cStoreLP`: the point-2752 statement with per-cell receipts and NO loose-fee table. Adapted from `Uniform2752FinalPTopPoint36Store` (`witnessed_point2752_36cStore`, on main);
changes: the ledger is `External.LedgerP` (`Uniform2752FinalPLedgerP`, no `reg`), through `witnessed_point2752_at92CellsSTLP` and `witnessPinnedS_of_comparisonLP`, so `qL`, `hLoose`, `hrL`, `totalL`, `aL`
and `qFeeLS` disappear. The cell hypotheses are discharged by `tables_of_receipts_store A D` (`D` the 40 Product cells' `CellData`, `A` the 44 aligned cells) as before; `total : a+dd <= 21150` (the ledger pool 22400
follows), `hd : dd <= 1150`. Everything else (`hm`, `hr`, `hh`, the column, `cmp`, `hi`, `law`, `short`, `weak`, `loss`, `top`) is as in the adapted statement.
Open inputs: `D` (the `CellData` fields, status (c)), `hm hr hh hcol hc`, `total hd`, and `cmp law short weak loss top`. Joint satisfiability: not claimed.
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

theorem witnessed_point2752_36cStoreLP (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellData k i)
    {a dd : ℚ}
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qMeanS A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qFeeS A D) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.ScalarStore.quoteDiagS A D) ≤ c)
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
  witnessed_point2752_at92CellsSTLP keys fail (fun k => amount k - gap k) Q actual Fpt36 validAtOff_point2752_36
    (by norm_num) (by norm_num)
    (Uniform2754.ChainDetailed.ScalarStore.tables_of_receipts_store A D).1
    (Uniform2754.ChainDetailed.ScalarStore.tables_of_receipts_store A D).2.1
    total hd hm hr hh (Uniform2754.ChainDetailed.ScalarStore.quoteDiagS A D)
    (fun _ => (Uniform2754.ChainDetailed.ScalarStore.tables_of_receipts_store A D).2.2) c hcol
    (fun w => by rw [Fpt36_eq]; exact hc) low
    (witnessPinnedS_of_comparisonLP point2752 keys fail coin v adv n Q amount gap actual meanCapEnds_5713 point2752_inScan
      (ledger_point2752LP (total.trans (by norm_num)) (hd.trans (by norm_num))
        (mean_cells (Uniform2754.ChainDetailed.ScalarStore.tables_of_receipts_store A D).1 hm) (high_point2752_92 hh))
      cmp hi law short weak loss top)

#print axioms witnessed_point2752_36cStoreLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
