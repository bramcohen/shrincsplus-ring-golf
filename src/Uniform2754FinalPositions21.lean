import Uniform2754FinalFixed21
import Uniform2754FinalSaltStable21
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

open _root_.Alias29.Shortage.Replay.Salted (Contains index validIndex)
open _root_.Alias29.Shortage.Keys.Family (fails_install exactCut)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
def hasSalts {D : Finset Query} (inc : book ⊆ D) : Contains D :=
  fun sk m => inc (_root_.Alias29.U2754.Images.Bank.included (q:=secretAt sk m) rfl)
def runSalts : Contains (runDomain z opponent) :=
  hasSalts (D:=runDomain z opponent) subset_union_left

def saltPositions (sk : SecretKey) : Experiment.Placement ↥(runDomain z opponent) Message where
  pick _ := ⟨index (runSalts z opponent) sk,validIndex (runSalts z opponent) sk⟩
  fixed _ _ _ := rfl

def preserved (k : RunKey z opponent) (v : Message → _root_.Alias29.Shortage.Ans) :
    fixedFailures z opponent (k.1,(saltPositions z opponent k.1).install k.2 v) =
    fixedFailures z opponent k :=
  fails_install (domainOpen z opponent) k.2 exactCut k.1 (saltPositions z opponent k.1)
    (fun j => secretTag k.1 j) v

def perMessage (k : RunKey z opponent) (v : Message → _root_.Alias29.Shortage.Ans) (m : Message) :
    (saltPositions z opponent k.1).install k.2 v (index (runSalts z opponent) k.1 m) = v m :=
  Experiment.Placement.fresh (saltPositions z opponent k.1) k.2 v m
#print axioms preserved
#print axioms perMessage
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
