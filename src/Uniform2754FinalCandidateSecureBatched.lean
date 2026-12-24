import Uniform2754ChainPhysicalInvoiceBatched
import Uniform2754FinalCandidateSecureFit
import Uniform2754FinalCandidateSecureMachineFit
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


/-- Ideal security of the candidate with the price side given by the price inequalities and the deep bound.
The hypotheses are exactly: the six price inequalities (`Inputs batchedTargets`), the deep bound, the coupling, `okRun`, the keygen floor, `hout`/`hcalls`. -/
theorem candidateIdealSecureBatched (z : Service) (okRun : ∀ k, LocalMatches z k)
    (h : Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Inputs Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedTargets)
    (deep : Reentry.largeBill (Reentry.during Reentry.deepRate) ≤ Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedDeep / 10^6)
    (kg : ∀ h sk, 3 ≤ calls h (candidateRun z .keygen sk))
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → Nonempty (Coupling z opponent Q)) :
    IdealSecure (candidateRun z) :=
  candidateIdealSecureFit z okRun (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedFit h deep) kg coupling
#print axioms candidateIdealSecureBatched

/-- Candidate security with the price side given by the price inequalities and the deep bound.
The hypotheses are exactly: the six price inequalities (`Inputs batchedTargets`), the deep bound, the coupling, `okRun`, the keygen floor, `hout`/`hcalls`. -/
theorem candidateSecurityBatched (z : Service) (okRun : ∀ k, LocalMatches z k)
    (h : Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Inputs Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedTargets)
    (deep : Reentry.largeBill (Reentry.during Reentry.deepRate) ≤ Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedDeep / 10^6)
    (kg : ∀ h sk, 3 ≤ calls h (candidateRun z .keygen sk))
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → Nonempty (Coupling z opponent Q))
    (layout : ShrincsGolf.Layout) (image : Program → ShrincsGolf.Riscv.Image)
    (hout : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      (evalWithAnswerFn h
        ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input)).output =
        evalWithAnswerFn h (candidateRun z p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      calls h (candidateRun z p input) ≤
        calls h ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input)) :
    (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).Security :=
  candidateSecurityFit z okRun (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedFit h deep) kg coupling layout image hout hcalls
#print axioms candidateSecurityBatched

/-- Candidate security with the key generation floor stated on the machine programs of the submission.
The hypotheses are exactly: the six price inequalities (`Inputs batchedTargets`), the deep bound, the coupling, `okRun`, the machine keygen (`mfloor`) floor, `hout`/`hcalls`. -/
theorem candidateSecurityMachineBatched (z : Service) (okRun : ∀ k, LocalMatches z k)
    (h : Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Inputs Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedTargets)
    (deep : Reentry.largeBill (Reentry.during Reentry.deepRate) ≤ Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedDeep / 10^6)
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → Nonempty (Coupling z opponent Q))
    (layout : ShrincsGolf.Layout) (image : Program → ShrincsGolf.Riscv.Image)
    (hout : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      (evalWithAnswerFn h
        ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input)).output =
        evalWithAnswerFn h (candidateRun z p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      calls h (candidateRun z p input) ≤
        calls h ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input))
    (mfloor : ∀ h sk, 3 ≤ calls h
      (machinePrograms (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission) .keygen sk)) :
    (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).Security :=
  candidateSecurityMachineFit z okRun (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.batchedFit h deep) coupling layout image hout hcalls mfloor
#print axioms candidateSecurityMachineBatched
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
