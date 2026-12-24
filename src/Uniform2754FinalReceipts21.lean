import Uniform2754FinalKept21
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
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)

namespace Kept
open _root_.Alias29.Contest
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
open Physical
open JointServices.Expense
structure Evidence {E : Type} [Fintype E] {Q : ℕ} (ξ : Law E) (p : E → Basis)
    (f : Failures) (v : E → Dispatch Q) (a : ∀ e r H, Execution p f v e r H)
    (amount : ℝ≥0∞) where
  seed : E → Starts → SecretKey
  data : E → Starts → Table → Hash
  keep : E → Starts → Table → Rows → Prop
  hs : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
    (a (e,b) r H).sk = seed e r
  ho : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
    (a (e,b) r H).oracle = fun U => mergeH (data e r U) b H
  hk : ∀ e, ∀ b ∈ support (SF (encoded (f:=f) p e)), ∀ r, ∀ H ∈ support (ST (encoded (f:=f) p e)),
    (a (e,b) r H).keep = fun U => keep e r U (combined b H)
  I : Type
  J : Type
  [finite : Fintype I]
  μ : Law I
  slots : Slots J (I × (Fin (Q-2) → _root_.Alias29.Shortage.Ans)) (Q-2)
  paid : slots.Receipts μ amount (rawAverage ξ (originalScenes (f:=f) p) (award v seed data keep))
end Kept
end Fresh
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
theorem fundedReceipts21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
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
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedOccurrence21 ξ fail p Q x (fun k => Fresh.Kept.supply (p k) (fail k) (x k) (a k))
    keys actual trial win lower g prior matchKeys trees pool extra early complete late corr low hi ?_ top
  intro k hk ok
  let r := receipts k hk ok
  letI := r.finite
  exact Fresh.Kept.measured (ξ k) (p k) (fail k) (x k) r.seed r.data r.keep (a k) r.μ r.slots
    (observedWin trial win k) ok r.hs r.ho r.hk r.paid
#print axioms fundedReceipts21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
