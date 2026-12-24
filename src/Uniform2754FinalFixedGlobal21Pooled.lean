import Uniform2754FinalGuideGlobal21Pooled
import Uniform2754FinalGuideGlobal21
import Uniform2754FinalFixed21Pooled
import Uniform2754FinalFixed21
import Uniform2754FinalFixedGlobal21
import Uniform2754SmallPanelComplete
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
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

/-! UNTESTED. Pooled twin: the small pool of the Panel replaces cap2 and the 5,765 pool. -/
set_option autoImplicit false
theorem fundedResampledGlobal21Pooled
    (dist : RunKey z opponent → Law E)
    (basis : RunKey z opponent → E → Physical.Basis)
    (dispatch : RunKey z opponent → E → Dispatch Q)
    (exec : ∀ k e r H, Fresh.Kept.Execution (basis k) (fixedFailures z opponent k) (dispatch k) e r H)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 273258277/10^5)
    (pool : (fourPrice+threePrice+residualPrice+123/1000) + d1 ≤ 62378397285/10^7)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (global : expectedValue (original (runDomain z opponent))
        (fun k => Pr[InstallGame.wins Q | refreshedTrial z opponent sites k]) ≤
      expectedValue (original (runDomain z opponent))
        (globalPay dist (fixedFailures z opponent) basis Q dispatch exec
          (fun k => Pr[InstallGame.wins Q | refreshedTrial z opponent sites k])) +
        ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedGuideGlobal21Pooled dist (fixedFailures z opponent) basis Q dispatch exec (original (runDomain z opponent))
    (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q) z opponent
    (fun k => pure k) (fixedFailures z opponent) ?_ ?_ (fixedForest z opponent) high choose four three other cap1 pool low hi
    global okRun (refreshedMean Q z opponent sites).le
  · simp
  · intro k t ht
    have eq : t = k := by simpa using ht
    rw [eq]
#print axioms fundedResampledGlobal21Pooled
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
