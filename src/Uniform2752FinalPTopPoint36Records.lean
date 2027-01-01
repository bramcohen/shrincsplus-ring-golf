import Uniform2752FinalPTopPoint36StoreLP
import Uniform2752FinalPComparisonOfRecordsP

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessed_point2752_36cRecords`: `witnessed_point2752_36cStoreLP` (on main) with its hypothesis `cmp : Comparison point2752 fail coin v adv n Q amount gap` replaced by the data of
`comparison_of_recordsP` (Uniform2752FinalPComparisonOfRecordsP, on main). The coin law, the scan inputs, the adversary and the counts are no longer free: they are
`coin := law (coinLawP point2752 ξ fail p) Q`, `v := fun k j => (p k j.1.1.1).value`, `adv := driver Q (families Q (retainedRecordsP point2752 fail p Q x a))`, `n := fun _ _ => 0`
(as `comparison_of_recordsP` fixes them); `keys` and `law : Laws keys fail` stay as in the adapted statement. Conclusion unchanged: `actual <= ENNReal.ofReal (Q * (1/2^127))`.
Final hypothesis set (names as in the statement; status in brackets):
- the records: `ξ : K -> Law E`, `p : K -> E -> Physical.BasisP point2752`, `x : K -> E -> Dispatch Q`, `a : forall k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H` [(c) data of the play];
- `amount gap raw : K -> ENNReal`, `b : K -> Rat`, `env : forall k h, Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h` [fields g nf rawLaw cover retry; (c)],
  `debit : forall k, usable (fail k) -> ENNReal.ofReal (Fresh.retryShare Q (b k)) + raw k <= gap k` [(c)], `other : forall k, not usable (fail k) -> amount k <= 1` [(b)/(c)];
- the 40 Product cells' `D : forall k i, (k,i) notin A -> Reentry.CellData k i` over the aligned set `A`, with `hm hr hh hcol hc` [(a)/(c) as in `witnessed_point2752_36cStoreLP`], `total : a+dd <= 21150`, `hd : dd <= 1150`, `low : 3 <= Q`, `hi : Q-2 <= 2^127`;
- `law`, `short`, `weak`, `loss`, `top` exactly as in `witnessed_point2752_36cStoreLP`.
Gone: `cmp`, `coin`, `v`, `adv`, `n` and, with them, the two game identities (`mainGame`/`rareGame`) and the loose-fee table.
Adapted from `Uniform2752FinalPTopPoint36Store`/`StoreLP` (`witnessed_point2752_36cStoreLP`); changes: `cmp` is supplied by `comparison_of_recordsP`, whose hypotheses are added. Joint satisfiability: not claimed.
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

theorem witnessed_point2752_36cRecords (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellData k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qMeanS A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qFeeS A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.ScalarStore.quoteDiagS A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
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
  witnessed_point2752_36cStoreLP (keys:=keys) (fail:=fail) (coin:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.law (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.coinLawP point2752 ξ fail p) Q) (v:=fun k j => (p k j.1.1.1).value)
    (adv:=Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.driver Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.families Q (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.retainedRecordsP point2752 fail p Q x a))) (n:=fun _ _ => 0) (Q:=Q) (amount:=amount) (gap:=gap) (actual:=actual)
    A D total hd hm hr hh c hcol hc low
    (Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.comparison_of_recordsP (P:=point2752) (ξ:=ξ) (fail:=fail) (p:=p) (Q:=Q) (x:=x) (a:=a)
      (amount:=amount) (gap:=gap) (raw:=raw) (b:=b) env debit other)
    hi law short weak loss top

#print axioms witnessed_point2752_36cRecords
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
