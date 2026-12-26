import Uniform2752FinalPSupply
import Uniform2754FinalFixedGlobal21

/-!
Statement and proofs; built by the lead before landing.

Statement first. Two theorems, for a service `z`, an opponent, `Q` and a placement `sites` of the salt positions (as in `fundedResampledGlobal21`, Uniform2754FinalFixedGlobal21), with
`keys := original (runDomain z opponent)` and `amount := observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)` (the observed win probability of the refreshed trial):
* `ideal_fixed : expectedValue ($ᵗ SecretKey) (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys amount`: the `ideal` input of `top_of_experiment` (Uniform2752FinalPSupply) [status (b)]; it is
  `(refreshedMean Q z opponent sites).le` (Uniform2754FinalFixed21 60, landed; an equality), the same step `fundedResampledGlobal21` passes to `fundedGuideGlobal21`;
* `top_fixed (okRun : ∀ k, LocalMatches z k) : Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ ofReal (1/2^132) + ofReal biasFactor * expectedValue keys amount`: `top_of_experiment` with that
  `keys`, `amount` and `ideal_fixed`; the only open input is `okRun`.
`okRun : ∀ k, LocalMatches z k` (Uniform2754ImagesKeptLazy 106: for the installed service `z`, the local run of every secret key is covered by the search attempt, `calls h d ≤ w.calls` and `w.retry = retryOf ..`) is a property of the
candidate service, an input of `candidateIdealSecure` (Uniform2754FinalCandidateSecure) too; status (c), not closable from the chain on main. `top` of `StoreUAC`/`RecordsUAC` is `top_fixed` with `amount := observedWin ..`.
Adapted from `fundedResampledGlobal21` (the `ideal` step) and `top_of_experiment`; changes: only these two steps are kept. Joint satisfiability: `ideal_fixed` has no hypotheses beyond the placement; `top_fixed` as `okRun`.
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

variable {J : Type} [Fintype J] [DecidableEq J]
    (sites : SecretKey → Experiment.Placement ↥(runDomain z opponent) J)

theorem ideal_fixed (Q : ℕ) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun k => (runPackets Q z opponent k).ideal) ≤
      expectedValue (original (runDomain z opponent))
        (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) :=
  (refreshedMean Q z opponent sites).le

theorem top_fixed (Q : ℕ) (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
        expectedValue (original (runDomain z opponent))
          (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) :=
  top_of_experiment (keys := original (runDomain z opponent)) (z := z) (opponent := opponent) (Q := Q)
    (amount := observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) okRun
    (ideal_fixed z opponent sites Q)

#print axioms ideal_fixed
#print axioms top_fixed
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
