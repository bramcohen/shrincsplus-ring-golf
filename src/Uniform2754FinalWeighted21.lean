import Uniform2754FinalReceipts21
import Uniform2754FinalPackets21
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
open ShrincsGolf (Message)
open Projection
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace KeptNet
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, Fresh.Kept.Execution (p k) (fail k) (x k) e r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Reentry.Ordinary2754
theorem fundedWeighted21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    (pool : (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 243457678/10^5)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    (layout : K → Ω → _root_.Alias29.U2754.Images.Packet → List ℕ)
    {A : Type} (realRun : ProbComp A) (success exceptional : A → Prop)
    (game : actual ≤ Pr[success | realRun])
    (bad : Pr[exceptional | realRun] ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ))
    (good : Pr[fun z => success z ∧ ¬ exceptional z | realRun] ≤
      expectedValue keys (weightedWin trial win layout)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedReceipts21 ξ fail p Q x a keys actual trial win lower g prior matchKeys trees
    pool extra early complete late corr low hi receipts ?_
  refine game.trans (le_trans ?_ (add_le_add bad (good.trans (transferPackets keys trial win layout))))
  simp only [probEvent_eq_ev_ind]
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support
  intro z _
  by_cases e : exceptional z
  · rw [ind_of e]
    by_cases h : success z
    · rw [ind_of h]; exact le_add_of_nonneg_right (by exact bot_le)
    · rw [ind_of_not h]; exact bot_le
  · rw [ind_of_not e, zero_add]; simp only [e, not_false_eq_true, and_true, le_refl]
#print axioms fundedWeighted21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
