import Uniform2754FinalPacketTrial21
import Uniform2754FinalRun21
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



open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Bank (Context book included)
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches allCalls service)
open _root_.Alias29.Shortage (Ans)
open _root_.Uniform2754.Calls (Fair)
open External
attribute [local irreducible] _root_.Alias29.U2754.Images.Kept.paid _root_.Alias29.U2754.Images.Bank.book


open _root_.Alias29.Images.Tree (seed128)
private theorem swapDraw {A B C G : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (h : (univ.image f).Nonempty) (d : ProbComp G)
    (next : A → G → ProbComp C) (pay : C → ℝ≥0∞) :
    expectedValue (Counter92.redraw f h (fun a => d >>= next a)) pay =
    expectedValue d (fun g => expectedValue (Counter92.redraw f h (fun a => next a g)) pay) := by
  simp only [Counter92.redraw,expectedValue_bind]
  rw [ev_swap d]
  apply congrArg (expectedValue _)
  funext u
  rw [ev_swap]

variable (z : Service) (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size)
abbrev RunKey := Seed (runDomain z opponent)

def canonicalTrial (k : RunKey z opponent) : ProbComp (Bool × ℕ) :=
  Counter92.redraw unpackCoefficients layouts_nonempty fun r =>
    liveTrial z k.1 (candidateRun z) opponent (runDomain z opponent) subset_union_left
      (install (seed128 k.1) (runDomain z opponent) (fun _ => subset_union_left (included rfl)) r k.2)

theorem canonicalMean :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun sk => (runPackets Q z opponent sk).ideal) =
    expectedValue (original (runDomain z opponent))
      (observedWin (canonicalTrial z opponent) (fun _ => InstallGame.wins Q)) := by
  rw [original,expectedValue_bind]
  apply congrArg (expectedValue _)
  funext k
  unfold runPackets
  refine (packetTrial_mean z k (candidateRun z) opponent Q (runDomain z opponent) subset_union_left (seed128 k)).symm.trans ?_
  simp only [observedWin,probEvent_eq_ev_ind,expectedValue_bind,expectedValue_pure]
  exact swapDraw unpackCoefficients layouts_nonempty (tableDraw (runDomain z opponent))
    (fun r h => liveTrial z k (candidateRun z) opponent (runDomain z opponent) subset_union_left
      (install (seed128 k) (runDomain z opponent) (fun _ => subset_union_left (included rfl)) r h))
    (fun x => ind (InstallGame.wins Q x))
#print axioms canonicalMean
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
