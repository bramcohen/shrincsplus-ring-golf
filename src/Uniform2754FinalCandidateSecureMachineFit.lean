import Uniform2754FinalCandidateSecureFit
import Uniform2754FinalCandidateSecureMachine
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


/-- Ideal security of the candidate for every opponent and every `Q ≥ 3`, with the price side given
only by `fit`. This is the part of `candidateIdealSecureFit` that does not use a key generation floor.
The hypothesis `fit` is supplied by either wrapper (`fit_route21`, `fit_pooled`); the pooled wrapper is the one the current price figures need (4977.434813 + 1012.982 = 5990.416813 exceeds the route21 pool 5765.18678 and fits the pooled bound 6237.8397285), so `fit_route21` is not the live one. -/
theorem candidateIdealSecureFit_ge (z : Service) (okRun : ∀ k, LocalMatches z k)
    (fit : ∃ room : ℚ, Reentry.Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain)
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → HasCoupling z opponent Q)
    (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ) (low : 3 ≤ Q) :
    Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q |
        _root_.Alias29.Contest.experiment (candidateRun z) opponent] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [←normalize]
  by_cases hi : Q-2 ≤ 2^127
  · obtain ⟨E0, fin0, dist0, basis0, dispatch0, exec0, global0⟩ := coupling opponent Q low hi
    letI := fin0
    refine (fundedMessagesGlobalFit21 (Q := Q) (z := z) (opponent := opponent)
      dist0 basis0 dispatch0 exec0 fit low hi global0 okRun).trans (le_of_eq ?_)
    first | (push_cast; rfl) | push_cast | simp
  refine probEvent_le_one.trans ?_
  rw [←ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have le : (2:ℚ)^127 ≤ Q := by
    have : 2^127 ≤ Q := by omega
    exact_mod_cast this
  have : (1:ℚ) ≤ Q*(1/2^127) := by rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact le
  exact_mod_cast this
#print axioms candidateIdealSecureFit_ge

/-- Candidate security with the key generation floor stated on the machine programs of the
submission and the price side given only by `fit`.
The hypothesis `fit` is supplied by either wrapper (`fit_route21`, `fit_pooled`); the pooled wrapper is the one the current price figures need (4977.434813 + 1012.982 = 5990.416813 exceeds the route21 pool 5765.18678 and fits the pooled bound 6237.8397285), so `fit_route21` is not the live one. -/
theorem candidateSecurityMachineFit (z : Service) (okRun : ∀ k, LocalMatches z k)
    (fit : ∃ room : ℚ, Reentry.Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain)
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → HasCoupling z opponent Q)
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
    (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).Security := by
  intro adversary Q hQ
  by_cases low : 3 ≤ Q
  · exact security_of_ideal_ge (sub := ⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩)
      (ideal := candidateRun z)
      (fun opponent Q' hQ' => candidateIdealSecureFit_ge z okRun fit coupling opponent Q' hQ')
      hout hcalls adversary Q low
  · have h0 := security_below_keygen_of
      (machinePrograms (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission))
      3 mfloor adversary Q (by omega)
    rw [machine_experiment] at h0
    exact (le_of_eq h0).trans (zero_le _)
#print axioms candidateSecurityMachineFit
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
