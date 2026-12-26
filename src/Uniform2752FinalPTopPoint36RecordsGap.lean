import Uniform2752FinalPTopPoint36RecordsUA
import Uniform2752FinalPComparisonOfRecordsP

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cRecordsGap`: `witnessed_point2752_36cRecordsUA` (on main) with the free `gap : K -> ENNReal` and the hypothesis `debit` replaced by the definition
`gapOf fail Q b raw k := if usable (fail k) then ofReal (retryShare Q (b k)) + raw k else 0`; `debit` then holds by `le_rfl` (`debit_gapOf`), and `loss` is stated for `gapOf`:
`expectedValue keys (gapOf fail Q b raw) <= ofReal ((Q-2)*perAction)`. What remains to construct the records environment from the data of a play, per key `k` with `usable (fail k)`:
`env k h : EnvironmentP ...` is `g`, `nf`, `rawLaw : amount k <= rawAverage ... g + raw k`, `cover`, `retry` (status (c): the lower-level win bound `g` below `winsAtP` on the support, its
`rawAverage` against the observed win probability `amount k`, the retry mass `billed ... <= retryShare Q (b k)`); `other` is `amount k <= 1` for unusable `k` (status (b): a probability).
`raw k` and `b k` are free slack parameters: `raw k` is the part of `amount k` not covered by `g`, `b k` bounds the retry mass.
`loss_of_parts`: `loss` follows from `E[usable-part of ofReal (retryShare Q (b k))] <= r1`, `E[usable-part of raw k] <= r2` and `r1 + r2 <= ofReal ((Q-2)*perAction)` (the 2,754 coupling `global`
with `gap := observedWin - globalPay` is what supplies the two expectations; status (c)). Adapted from `Uniform2752FinalPTopPoint36RecordsUA`; changes: `gap` -> `gapOf`, `debit` removed, `loss`
for `gapOf`. Joint satisfiability: not claimed.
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

def gapOf (fail : K → Failures) (Q : ℕ) (b : K → ℚ) (raw : K → ℝ≥0∞) (k : K) : ℝ≥0∞ :=
  if usable (fail k) then
    ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k
  else 0

theorem debit_gapOf (fail : K → Failures) (Q : ℕ) (b : K → ℚ) (raw : K → ℝ≥0∞) :
    ∀ k, usable (fail k) →
      ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤
        gapOf fail Q b raw k := by
  intro k h
  unfold gapOf
  rw [if_pos h]

theorem loss_of_parts (keys : ProbComp K) (fail : K → Failures) (Q : ℕ) (b : K → ℚ) (raw : K → ℝ≥0∞)
    (r1 r2 : ℝ≥0∞)
    (h1 : expectedValue keys (fun k => if usable (fail k) then
      ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) else 0) ≤ r1)
    (h2 : expectedValue keys (fun k => if usable (fail k) then raw k else 0) ≤ r2)
    (h3 : r1 + r2 ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ)) :
    expectedValue keys (gapOf fail Q b raw) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ) := by
  have e : gapOf fail Q b raw = fun k => (if usable (fail k) then
      ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) else 0) +
      (if usable (fail k) then raw k else 0) := by
    funext k
    unfold gapOf
    split_ifs <;> simp
  rw [e, expectedValue_add]
  exact (add_le_add h1 h2).trans h3

theorem witnessed_point2752_36cRecordsGap (A : Set (Fin 3 × Fin 28))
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
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (law : Laws keys fail)
    (loss : expectedValue keys (gapOf fail Q b raw) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_36cStoreUA (keys:=keys) (fail:=fail) (coin:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.law (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.coinLawP point2752 ξ fail p) Q) (v:=fun k j => (p k j.1.1.1).value)
    (adv:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.driver Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.families Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.retainedRecordsP point2752 fail p Q x a))) (n:=fun _ _ => 0) (Q:=Q) (amount:=amount) (gap:=gapOf fail Q b raw) (actual:=actual)
    A D total hd hm hr hh c hcol hc low
    (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.comparison_of_recordsP (P:=point2752) (ξ:=ξ) (fail:=fail) (p:=p) (Q:=Q) (x:=x) (a:=a)
      (amount:=amount) (gap:=gapOf fail Q b raw) (raw:=raw) (b:=b) env (debit_gapOf fail Q b raw) other)
    hi law (fun _ _ => by norm_num) loss top

#print axioms debit_gapOf
#print axioms loss_of_parts
#print axioms witnessed_point2752_36cRecordsGap
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
