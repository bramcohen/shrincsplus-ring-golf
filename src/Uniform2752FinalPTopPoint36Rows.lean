import Uniform2752FinalPTopPoint36S

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cRows`: `witnessed_point2752_36cS` with the witness `e : WitnessPinnedS keys fail pay Q actual point2752 6` replaced by
its fields: `law`, `short`, `weak`, `unit`, `bridge` exactly as in `WitnessPinnedS`, and, in place of the `window` field, the per-key data
`data : forall k, strong (fail k) -> 380688 <= Q-2 -> exists (J, Msg, nu, u, adv, w, r), (w,r) in AllRows.rows /\ (w.lo <= Q-2 \/ w = tightG) /\ w in tightTable /\
Q-2 <= w.hi /\ pay k <= Stopped.splitRisk nu (fun j => Spec.game (u j)) adv (Q-2)` (the last conjunct is the named price link). The witness is built as
`<law, short, windowField_of_rows .. data, weak, unit, bridge>`, with the ledger input of `windowField_of_rows` the `ledger_point2752 ..` term of
`witnessed_point2752_at92S` (same hypotheses), `hE := meanCapEnds_5713`, `hK := point2752_inScan`.

New corollary (no old counterpart); adapted from Uniform2752FinalPWitnessFromRow (`windowField_of_rows`) and Uniform2752FinalPTopPoint36S.
Named hypotheses and 5713 status: as in `witnessed_point2752_36cS`, with the abstract witness replaced by the per-key row data (c) and the price link (c);
`law short weak unit bridge` are the other fields of the witness (producer's obligations). Joint satisfiability: not claimed; the data exist exactly when
the attack produces, per strong key, a row in `AllRows.rows` and a posted-risk bound.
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

theorem witnessed_point2752_36cRows {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ}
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
  witnessed_point2752_36cS keys fail pay Q actual cert total hd hm hr hh quoteDiag cellDiag c hcol hc low
    ⟨law, short,
      windowField_of_rows (fail := fail) (pay := pay) (Q := Q) point2752 meanCapEnds_5713 point2752_inScan
        (ledger_point2752 (by norm_num) (total.trans (by norm_num)) (hd.trans (by norm_num))
          (mean_point2752 cert hm) (regular_point2752 cert hr) (high_point2752_92 hh)) data,
      weak, unit, bridge⟩

#print axioms witnessed_point2752_36cRows
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
