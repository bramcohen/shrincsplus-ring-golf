import Uniform2752FinalPTopPoint36StoreUA
import Uniform2752FinalPComparisonOfRecordsP

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cRecordsUA`: `witnessed_point2752_36cRecordsB` (on main) without the hypotheses `short` and `weak`: they are produced by the schedule bounds
(`witnessed_point2752_36cStoreUA`, Uniform2752FinalPTopPoint36StoreUA). The records, `amount gap raw b`, `env`, `debit`, `other`, the 40 Product cells `D` over `A`, `hm hr hh hcol hc`,
`total`, `hd`, `hi`, `law`, `loss`, `top` are exactly those of `witnessed_point2752_36cRecordsB` (same status per input); the coin, inputs, adversary and counts are fixed by `comparison_of_recordsP`,
and `hn` is `fun _ _ => by norm_num` because `n := fun _ _ => 0`. Conclusion unchanged: `actual <= ENNReal.ofReal (Q * (1/2^127))`. Adapted from `Uniform2752FinalPTopPoint36RecordsB`;
changes: `StoreLPB` -> `StoreUA`; `short`, `weak` removed. Remaining open inputs after this: `law` (law_of_seeds), `top` (top_of_experiment), `loss` (GlobalHolds coupling), the records data
and the `CellDataB` fields; none of them is a short/weak input. Joint satisfiability: not claimed.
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

variable {K E : Type} [Fintype E] (keys : ProbComp K) (fail : K → Failures)
    (ξ : K → Law E) (p : K → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : K → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
    (amount gap raw : K → ℝ≥0∞) (b : K → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsUA (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (law : Laws keys fail)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cStoreUA (keys:=keys) (fail:=fail) (coin:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.law (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.coinLawP point2752 ξ fail p) Q) (v:=fun k j => (p k j.1.1.1).value)
    (adv:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.driver Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.families Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.retainedRecordsP point2752 fail p Q x a))) (n:=fun _ _ => 0) (Q:=Q) (amount:=amount) (gap:=gap) (actual:=actual)
    A D total hd hm hr hh c hcol hc low
    (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.comparison_of_recordsP (P:=point2752) (ξ:=ξ) (fail:=fail) (p:=p) (Q:=Q) (x:=x) (a:=a)
      (amount:=amount) (gap:=gap) (raw:=raw) (b:=b) env debit other)
    hi law (fun _ _ => by norm_num) loss top

#print axioms witnessed_point2752_36cRecordsUA
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
