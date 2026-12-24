import Uniform2754FinalCandidateSecure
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


/-- Ideal security of the candidate for every opponent and every `Q ≥ 3`. This is the part of
`candidateIdealSecure` that does not use a key generation floor. -/
theorem candidateIdealSecure_ge (z : Service) (okRun : ∀ k, LocalMatches z k)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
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
    refine (fundedMessagesGlobal21 (Q := Q) (z := z) (opponent := opponent)
      dist0 basis0 dispatch0 exec0 high choose four three other cap1 cap2 pool low hi
      global0 okRun).trans (le_of_eq ?_)
    first | (push_cast; rfl) | push_cast | simp
  refine probEvent_le_one.trans ?_
  rw [←ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have le : (2:ℚ)^127 ≤ Q := by
    have : 2^127 ≤ Q := by omega
    exact_mod_cast this
  have : (1:ℚ) ≤ Q*(1/2^127) := by rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact le
  exact_mod_cast this
#print axioms candidateIdealSecure_ge

/-- The transfer step of `security_of_ideal`, used only at budgets `Q ≥ 3`. -/
theorem security_of_ideal_ge {sub : Submission} {ideal : Programs sub.sizes}
    (hsec : ∀ (adv : Adversary sub.sizes) (Q : Nat), 3 ≤ Q →
      Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | _root_.Alias29.Contest.experiment ideal adv] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS)
    (hout : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))
    (adv : Adversary sub.sizes) (Q : Nat) (hQ : 3 ≤ Q) :
    Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | sub.securityExperiment adv] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  refine (_root_.Alias29.Contest.counted_event_le (sub.game adv) (_root_.Alias29.Contest.game ideal adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun r => r.1 = true ∧ r.2 ≤ Q) ?_).trans (hsec adv Q hQ)
  intro h
  rw [← _root_.Alias29.Contest.machine_game sub adv]
  apply _root_.Alias29.Contest.budget_dom h (_root_.Alias29.Contest.game (machinePrograms sub) adv) (_root_.Alias29.Contest.game ideal adv) _ (fun r => r = true) Q
  apply _root_.Alias29.Contest.game_dom h (machinePrograms sub) ideal
  intro p input
  apply _root_.Alias29.Contest.raw_dom h (machinePrograms sub p input) (ideal p input)
  · rw [machinePrograms, evalWithAnswerFn_map]; exact hout h p input
  · rw [machinePrograms, calls_map]; exact hcalls h p input
#print axioms security_of_ideal_ge

/-- Candidate security with the key generation floor stated on the machine programs of the
submission: for budgets below three the floor `mfloor` applies, for larger budgets the
funded-messages bound with the coupling. -/
theorem candidateSecurityMachine (z : Service) (okRun : ∀ k, LocalMatches z k)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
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
      (fun opponent Q' hQ' => candidateIdealSecure_ge z okRun high choose four three other cap1 cap2
        pool coupling opponent Q' hQ') hout hcalls adversary Q low
  · have h0 := security_below_keygen_of
      (machinePrograms (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission))
      3 mfloor adversary Q (by omega)
    rw [machine_experiment] at h0
    exact (le_of_eq h0).trans (zero_le _)
#print axioms candidateSecurityMachine
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
