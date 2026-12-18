import Uniform2754FinalExpense21
import Uniform2754HighSourceOrbitReviewed
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
    (raw : K → ℝ≥0∞) (b : K → ℚ)

theorem fundedReviewed21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {X Y : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (charges : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide charges)
    (retained : Reentry.tableCost (Ordinary2754.precisePrice charges) ≤ X/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ Y/10^6)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (pool : X + Y + 123/1000 ≤ 467218678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (env : ∀ k ∈ support keys, ∀ h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k)
      (observedWin trial win k) (raw k) (b k) h)
    (staged remainder : K → ℝ≥0∞)
    (split : ∀ k ∈ support keys, usable (fail k) →
      ENNReal.ofReal (b k : ℝ) + raw k ≤ staged k + remainder k)
    (stage : expectedValue keys staged ≤ ENNReal.ofReal (Expense.charge (Q-2) : ℝ))
    (left : expectedValue keys remainder ≤ ENNReal.ofReal (Expense.available (Q-2) : ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have high := OrbitReviewed.priced true false false 1093 OrbitReviewed.reviewed extra early
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using complete)
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using late) corr
  have debit := Expense.covered fail Q raw b keys hi staged remainder split stage left
  have paid := mean_gap_le ξ fail p Q x a (observedWin trial win) raw b keys env debit
  refine fundedPhysicalNet21 ξ fail p Q x a keys actual trial win lower g prior matchKeys trees
    guide ledger charges checks retained others high
    (d1:=151/138*1093-1135) (d2:=151/138*(467218678/10^5)-3738)
    ?_ ?_ ?_ ?_ ?_ low hi paid top
  · decide +kernel
  · linarith only [pool]
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms fundedReviewed21
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
