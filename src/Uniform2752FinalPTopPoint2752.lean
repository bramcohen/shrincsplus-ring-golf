import Uniform2752FinalPTopOffsetAPinned5713
import Uniform2752FinalPPinnedBounds
import Uniform2752FinalPLedgerPoint2752
import Uniform2752FinalPDiagColumn

/-!
Statement and proofs; built by the lead before landing.

New file (no old counterpart): the final statement at the scan point `point2752` (K = 5713), assembled from landed modules by
composition only. It is `witnessed_scanOffAPinned5713` (Uniform2752FinalPTopOffsetAPinned5713) with
* `Lg := ledger_point2752 R0 total hd (mean_point2752 cert hm) (regular_point2752 cert hr) (high_point2752 hh)`
  (Uniform2752FinalPLedgerPoint2752, Uniform2752FinalPPinnedBounds): the unscaled ledger, `aL := a+1`, `dL := dd`;
* `mean`, `regular`, `high` := `mean_point2752 cert hm`, `regular_point2752 cert hr`, `high_point2752 hh`;
* `diagL := fun w _ => diagL_point2752 quoteDiag c hcol hc w` (Uniform2752FinalPDiagColumn), the column total `c` a parameter.

Hypotheses of `witnessed_point2752` (the only ones; everything else is a landed theorem), with 5713 status:
* `P : Plan`, `cert : Certified P` (b: `Certified` of the candidate plan; the plan is a parameter here);
* the three scaled table totals `hm`, `hr`, `hh` (c): `ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) <= 40000/10^6`,
  `ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) + 30980811/151000000000000 <= a/10^6`,
  `ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) <= dd/10^6`: numeric facts about the candidate tables, not proved here;
* the column: `quoteDiag`, `cellDiag` (c: the per-cell bound on E[cut(width, X_ord)^2/(4*width)] over `actualGrid`), `c`, `hcol : ratio point2752 *
  tableCost quoteDiag <= c` (c: the column total; its figure is under repair) and `hc : c <= (28/100*19573)/10^6` (a: arithmetic once `c` is fixed);
* `a dd`, `total : a+dd <= 21423`, `hd : dd <= 1850`, `low : 3 <= Q` (a);
* `e : WitnessPinned keys fail pay Q actual point2752 6 I J` (the producer; the pin `u.g = actualGrid`, `u.c = actualHeavy` is an obligation
  on the producer, and the attack must yield a window at the actual data).
Conclusion: `actual <= ENNReal.ofReal (Q*(1/2^127))`.

What is NOT here: the three table totals, `cellDiag`, the column total, the producer `e`. None of them is claimed to hold. Joint
satisfiability: the hypotheses are numeric/structural inputs of the candidate; no witness is claimed, so the statement is not vacuous
only if the candidate's tables meet `hm`, `hr`, `hh` and the column meets `hcol`.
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

theorem witnessed_point2752 {P : Plan} (cert : Certified P) {a dd : ℚ}
    (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) ≤ dd/10^6)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (28/100 * 19573)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_scanOffAPinned5713 keys fail pay Q actual
    (ledger_point2752 (by norm_num) total hd (mean_point2752 cert hm) (regular_point2752 cert hr)
      (high_point2752 hh))
    total hd quoteDiag cellDiag (fun w _ => diagL_point2752 quoteDiag c hcol hc w)
    (mean_point2752 cert hm) (regular_point2752 cert hr) (high_point2752 hh) low e

#print axioms witnessed_point2752
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
