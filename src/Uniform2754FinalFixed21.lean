import Uniform2754FinalGuide21
import Alias29ColumnFamilyExactCut
import Uniform2754FinalCanonical21
import Uniform2754FinalResample21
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

def refreshedTrial (k : RunKey z opponent) :=
  Experiment.renew (sites k.1) (fun t => canonicalTrial z opponent (k.1,t)) k.2

theorem refreshedMean :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun k => (runPackets Q z opponent k).ideal) =
    expectedValue (original (runDomain z opponent))
      (observedWin (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q)) := by
  refine (canonicalMean Q z opponent).trans ?_
  simp only [original,expectedValue_bind,expectedValue_pure]
  apply congrArg (expectedValue _)
  funext sk
  exact Experiment.renew_mean (sites sk) (fun t => canonicalTrial z opponent (sk,t))
    (InstallGame.wins Q)

open _root_.Alias29.Shortage.Keys.Family (OpenSpace forest fails exactCut)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
theorem openOfCover {D : Finset Query} (cover : book ⊆ D) : OpenSpace D :=
  fun _ _ _ h => cover (_root_.Alias29.U2754.Images.Bank.included h.1)

theorem domainOpen : OpenSpace (runDomain z opponent) :=
  openOfCover (D:=runDomain z opponent) subset_union_left

def fixedFailures := fails (D:=runDomain z opponent) exactCut (domainOpen z opponent)
def fixedForest : Forest (D:=runDomain z opponent) (fixedFailures z opponent) :=
  forest (D:=runDomain z opponent) exactCut (domainOpen z opponent)

theorem fundedResampled21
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
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support (original (runDomain z opponent)), usable (fixedFailures z opponent k) →
      Fresh.Kept.Evidence (dist k) (basis k) (fixedFailures z opponent k) (dispatch k) (exec k)
        (Pr[InstallGame.wins Q | refreshedTrial z opponent sites k]))
    (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedGuide21 dist (fixedFailures z opponent) basis Q dispatch exec (original (runDomain z opponent))
    (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q) z opponent
    (fun k => pure k) (fixedFailures z opponent) ?_ ?_ (fixedForest z opponent) high choose four three other cap1 cap2 pool low hi
    receipts okRun (refreshedMean Q z opponent sites).le
  · simp
  · intro k t ht
    have eq : t = k := by simpa using ht
    rw [eq]
#print axioms refreshedMean
#print axioms fundedResampled21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
