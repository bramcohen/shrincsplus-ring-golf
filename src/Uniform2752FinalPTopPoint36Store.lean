import Uniform2752FinalPTopPoint36ComparisonTrue
import Uniform2752FinalPProductAssemblyStore

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cStore`: `witnessed_point2752_36cComparisonTrue` with its three cell hypotheses discharged by `tables_of_receipts_store` (Uniform2752FinalPProductAssemblyStore).
Adapted from `Uniform2752FinalPTopPoint36ComparisonTrue` (`witnessed_point2752_36cComparisonTrue`); changes: the hypotheses `cellMean`, `cellFee`, `cellDiag` and the tables `qMean`, `qFee`, `quoteDiag` are replaced by
`A : Set (Fin 3 x Fin 28)` (the 44 aligned cells), `D : forall k i, (k,i) notin A -> CellData k i` (the 40 Product cells) and the tables `qMeanS A D`, `qFeeS A D`, `quoteDiagS A D`; the three totals `hm`, `hr`, `hcol`/`hc`
are stated on those tables, everything else is unchanged.
LEDGER (loose fee): the ledger table is `qFeeLS A qL k i := if (k,i) in A then alFee k i else qL k i`. Aligned cells: `alFee` is the loose lane-16 bound from the store (`aligned_fee_loose`, the loose `Load.directFee` read
before `trueDirectFee_le`; landed lemmas only). Product cells: the receipts bound the true fee, not the loose `Load.directFee` (the Cauchy-Schwarz guard costs 310.33 millionths on the 40 cells), so the loose table `qL` and its
cell bound `hLoose : forall k i, (k,i) notin A -> tableRead Load.directFee k i <= qL k i` stay HYPOTHESES (status (c)); `hrL` and `totalL : aL+dd <= 21423` are on `qFeeLS A qL`.
Open inputs: `D` (the `CellData` fields, status (c)), `qL` and `hLoose` (status (c)), `hm hr hrL hh hcol hc`, `total totalL hd`, and `cmp law short weak loss top` as in the adapted statement.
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

theorem aligned_fee_loose (k : Fin 3) (i : Fin 28) :
    Reentry.tableRead Load.directFee k i ≤ Uniform2754.ChainDetailed.alFee k i := by
  have h1 := (Reentry.ChainBins.cell k (Nat.succ_pos i.val)
    (Uniform2754.ChainDetailed.authorized _root_.Uniform2754.Small.Panel.allPages k i)).2
  have l : Reentry.ChainBins.ledger (Uniform2754.ChainDetailed.plan Uniform2754.ChainCompact.Page.Dataset.store) 16 k i =
      Load.unitCap k * Uniform2754.ChainDetailed.expectation (i.val+1) (Event.width k)
        (fun r => (Uniform2754.ChainDetailed.S9.v (Event.width k) (i.val+1) r:ℚ)/Uniform2754.ChainGuard.U) :=
    Uniform2754.ChainDetailed.ledger_plan_eq Uniform2754.ChainCompact.Page.Dataset.store
      Uniform2754.ChainDetailed.S9.v Uniform2754.ChainDetailed.S9.prices k i
  have h2 : Reentry.tableRead Load.directFee k i ≤ Reentry.repairRate k i +
      Reentry.ChainBins.ledger (Uniform2754.ChainDetailed.plan Uniform2754.ChainCompact.Page.Dataset.store) 16 k i := h1
  rw [l] at h2
  exact h2

def qFeeLS (A : Set (Fin 3 × Fin 28)) (qL : Reentry.Rates) : Reentry.Rates :=
  fun k i => if (k,i) ∈ A then Uniform2754.ChainDetailed.alFee k i else qL k i

theorem witnessed_point2752_36cStore (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellData k i) (qL : Reentry.Rates)
    (hLoose : ∀ k i, (k,i) ∉ A → Reentry.tableRead Load.directFee k i ≤ qL k i)
    {a aL dd : ℚ}
    (total : a+dd ≤ 21150) (totalL : aL+dd ≤ 21423) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanS A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeS A D) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hrL : Draw2754P.ratio point2752 * tableCost (qFeeLS A qL) +
      (30980811/151000000000000 : ℚ) ≤ aL/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagS A D) ≤ c)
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
  witnessed_point2752_36cComparisonTrue keys fail coin v adv n Q amount gap actual
    (Uniform2754.ChainDetailed.tables_of_receipts_store A D).1
    (Uniform2754.ChainDetailed.tables_of_receipts_store A D).2.1
    (fun k i => by
      unfold qFeeLS
      by_cases hA : (k,i) ∈ A
      · rw [if_pos hA]; exact aligned_fee_loose k i
      · rw [if_neg hA]; exact hLoose k i hA)
    total totalL hd hm hr hrL hh (Uniform2754.ChainDetailed.quoteDiagS A D)
    (fun _ => (Uniform2754.ChainDetailed.tables_of_receipts_store A D).2.2) c hcol hc low cmp hi law short weak loss top

#print axioms aligned_fee_loose
#print axioms witnessed_point2752_36cStore
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
