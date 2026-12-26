import Uniform2752FinalPSupply
import Uniform2754FinalFixedGlobal21

/-!
Statement and proofs; built by the lead before landing.

Statement first. `law_fixed (z) (opponent) : Laws (original (runDomain z opponent)) (fixedFailures z opponent)`: the key law of the fixed-failure experiment, the `law : Laws keys fail` input of
`witnessed_point2752_36cRecordsUA` / `StoreUA` at `keys := original (runDomain z opponent)`, `fail := fixedFailures z opponent`. Its three inputs, as `law_of_seeds` (Uniform2752FinalPSupply, on main)
asks them, are all closed here, exactly as `fundedResampledGlobal21` closes them (Uniform2754FinalFixedGlobal21 71-79): `lower := fun k => pure k` and `g := fixedFailures z opponent`;
* `prior : 𝒮[keys >>= lower] = 𝒮[original D]` [status (b)]: `simp` (`bind_pure`);
* `matchKeys : forall k, forall t in support (lower k), fail k = g t` [(b)]: `support (pure k) = {k}`, so `t = k`;
* `trees : Forest g` [(b)]: `fixedForest z opponent` (Uniform2754FinalFixed21 80, landed).
Adapted from `fundedResampledGlobal21` (the lines closing `prior`, `matchKeys`, `trees`); changes: only these three steps, restated as a theorem about `Laws`. No hypothesis is left open.
Joint satisfiability: nothing to satisfy (no hypotheses beyond the service `z` and the opponent). `okRun` and `ideal` (inputs of `top_of_experiment`) are separate and not touched.
-/
set_option autoImplicit false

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

open scoped BigOperators
open _root_.Alias29.U2754.Images (Packet RawTable layouts unpackCoefficients fieldCount installedTransfer install request)
set_option synthInstance.maxSize 35000

open Reentry.Ordinary2754.Triple.Seam.PhysicalSum

open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches service engine programs)
open _root_.Alias29.U2754.Images.Bank (book)
open _root_.Alias29.Images.Tree (seed128)
variable (z : Service) (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size)

theorem law_fixed :
    Laws (original (runDomain z opponent)) (fixedFailures z opponent) :=
  law_of_seeds (keys := original (runDomain z opponent)) (fail := fixedFailures z opponent)
    (lower := fun k => pure k) (g := fixedFailures z opponent)
    (prior := by simp)
    (matchKeys := by
      intro k t ht
      have eq : t = k := by simpa using ht
      rw [eq])
    (trees := fixedForest z opponent)

#print axioms law_fixed
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
