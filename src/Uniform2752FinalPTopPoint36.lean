import Uniform2752FinalPTopOffsetAPinned5713
import Uniform2752FinalPTopOffsetAPinned
import Uniform2752FinalPFundedOffPoint36
import Uniform2752FinalPPinnedBounds
import Uniform2752FinalPLedgerPoint2752
import Uniform2752FinalPFundedOffPoint
import Alias29ContactsBill

/-!
Statement and proofs; built by the lead before landing.

New file (no old counterpart): the final statement at `point2752` (K = 5713) with the funding literals as PARAMETERS, so a later re-tune
needs no new chain, and its instance at the re-tuned values `Fpt36 = 36/100`, `cap = 21150`, `heavy = 1150`, `lin = 40000`, `L = 19573`.
Assembled from landed modules by composition only (nothing is proved here beyond the plumbing): `witnessedOffAPinned`
(Uniform2752FinalPWitnessOffsetAPinned) with `ends_5713`, `meanCapEnds_5713`, `end_smaller_5713`, `point2752_inScan`, `shortWeak_interval`,
`Dpt` and `dptEntry` (hdPos, hdb as in Uniform2752FinalPTopOffsetAPinned), `hF_point2752` (Uniform2752FinalPHeaderWindows),
`Lg := ledger_point2752 ..` (Uniform2752FinalPLedgerPoint2752) and `mean_point2752`, `regular_point2752`, `high_point2752`
(Uniform2752FinalPPinnedBounds).

`witnessed_point2752_at {cap heavy L : ℚ} (Fo) (hv : FundedOff.ValidAtOff point2752 Dpt Fo L cap heavy 40000) (hcap : cap ≤ 21423)
(hheavy : heavy ≤ 1850) ...`: `hcap`, `hheavy` are only used to feed `ledger_point2752`, which is stated with `total : a+dd ≤ 21423`,
`hd : dd ≤ 1850` (the unscaled ledger needs pool ≤ 22400, d ≤ 3200). The column check is `hcol : ratio point2752 * tableCost quoteDiag ≤ c` with
`hc : ∀ w, c ≤ (Fo w*L)/10^6`. `witnessed_point2752_36` is the instance with `validAtOff_point2752_36`
(Uniform2752FinalPFundedOffPoint36, numeric truth claimed by primary, not checked here) and `hc : c ≤ (36/100*19573)/10^6`.

Hypotheses and 5713 status: `P : Plan`, `cert : Certified P` (b); `hm hr hh` the three scaled table totals (c); `quoteDiag`, `cellDiag`,
the column total `c`, `hcol` (c), `hc` (a); `a dd total hd low` (a); `hv` (a, closed literal check; at the 36 instance it is
`validAtOff_point2752_36`); `e : WitnessPinned ..` (the producer; the pin `u.g = actualGrid`, `u.c = actualHeavy` is its obligation).
Not here: the three table totals, `cellDiag`, the column total, the producer. Joint satisfiability: none of the open inputs is claimed to hold;
the statement is not vacuous only if the candidate's tables meet `hm hr hh`, the column meets `hcol`, and `e` exists.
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

theorem witnessed_point2752_at {cap heavy L : ℚ} (Fo : Row → ℚ)
    (hv : Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fo L cap heavy 40000)
    (hcap : cap ≤ 21423) (hheavy : heavy ≤ 1850)
    {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) ≤ dd/10^6)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : ∀ w : Row, c ≤ (Fo w * L)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedOffAPinned keys fail pay Q actual point2752 meanCapEnds_5713 end_smaller_5713 point2752_inScan
    (ledger_point2752 (by norm_num) (total.trans hcap) (hd.trans hheavy) (mean_point2752 cert hm)
      (regular_point2752 cert hr) (high_point2752 hh))
    (shortWeak_interval ends_5713 point2752 point2752_inScan) Dpt Fo L cap heavy 40000
    (30980811/151000000000000 : ℚ) hv (by norm_num) total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag (fun w _ => hcol.trans (hc w))
    (mean_point2752 cert hm) (regular_point2752 cert hr) (high_point2752 hh)
    (fun u _ => Draw2754P.hF_point2752 u) low e

theorem witnessed_point2752_36 {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ}
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) ≤ dd/10^6)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at keys fail pay Q actual Fpt36 validAtOff_point2752_36 (by norm_num) (by norm_num)
    cert total hd hm hr hh quoteDiag cellDiag c hcol (fun w => by rw [Fpt36_eq]; exact hc) low e

#print axioms witnessed_point2752_at
#print axioms witnessed_point2752_36
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
