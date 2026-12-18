import Uniform2754FinalDirect21
import Uniform2754FinalLoads21
import Uniform2754OrdinaryHistoryOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def outsideFour := (univ : Finset (Fin 44)).filter (fun j => j.val < 28 ∨ 31 < j.val)
theorem outside_size : outsideFour.card = 40 := by decide +kernel

theorem outside_bound (charge : Fin 44 → ℚ)
    (paid : ∀ j ∈ outsideFour, tableCost (remaining j) ≤ charge j / 10^6) :
    tableCost otherLayers ≤ (∑ j ∈ outsideFour, charge j) / 10^6 := by
  rw [remainingSum, ←sum_subset (show outsideFour ⊆ univ from subset_univ _) (f:=fun j => tableCost (remaining j)) ?_, Finset.sum_div]
  · exact sum_le_sum paid
  · intro j _ h
    have c : covers j := by simp [outsideFour] at h; unfold covers; omega
    simp [tableCost,remaining,c]
#print axioms outside_size
#print axioms outside_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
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

open Reentry.Ordinary2754
theorem fundedRows21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    (loadCharge : Fin 26 → ℚ) (layerCharge : Fin 44 → ℚ)
    (loads : ∀ i, retainedAt i ≤ loadCharge i)
    (layers : ∀ j ∈ outsideFour, Reentry.tableCost (remaining j) ≤ layerCharge j / 10^6)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (pool : (∑ i, loadCharge i) + (∑ j ∈ outsideFour, layerCharge j) ≤ 467218678/10^5)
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
  exact fundedOccurrence21 ξ fail p Q x a keys actual trial win raw b lower g prior matchKeys trees
    (retained_bound loadCharge loads) (outside_bound layerCharge layers)
    extra early complete late corr pool low hi env staged remainder split stage left top
#print axioms fundedRows21
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
