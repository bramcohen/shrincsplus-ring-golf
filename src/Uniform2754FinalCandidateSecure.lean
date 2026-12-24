import Uniform2754FinalMessagesGlobal21
import Alias29ColumnSecurity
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


/-- The global price hypothesis of `fundedMessagesGlobal21` at the fixed failures. -/
def GlobalHolds {z : Service} {opponent : Adversary _root_.Alias29.U2754.Images.Kept.size} {Q : ℕ}
    (E : Type) [Fintype E] (dist : RunKey z opponent → Law E)
    (basis : RunKey z opponent → E → Physical.Basis)
    (dispatch : RunKey z opponent → E → Dispatch Q)
    (exec : ∀ k e r H, Fresh.Kept.Execution (basis k) (fixedFailures z opponent k) (dispatch k) e r H) :
    Prop :=
  expectedValue (original (runDomain z opponent))
        (fun k => Pr[InstallGame.wins Q | refreshedTrial z opponent (saltPositions z opponent) k]) ≤
      expectedValue (original (runDomain z opponent))
        (globalPay dist (fixedFailures z opponent) basis Q dispatch exec
          (fun k => Pr[InstallGame.wins Q | refreshedTrial z opponent (saltPositions z opponent) k])) +
        ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ)

/-- The single coupling input of the candidate security statement. -/
def HasCoupling (z : Service) (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size)
    (Q : ℕ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (dist : RunKey z opponent → Law E)
    (basis : RunKey z opponent → E → Physical.Basis)
    (dispatch : RunKey z opponent → E → Dispatch Q)
    (exec : ∀ k e r H, Fresh.Kept.Execution (basis k) (fixedFailures z opponent k) (dispatch k) e r H),
    GlobalHolds E dist basis dispatch exec

/-- The candidate is ideal-secure for every opponent and every `Q ≥ 1`. For `3 ≤ Q ≤ 2^127+2` this is `fundedMessagesGlobal21` with the coupling; for larger `Q` the bound exceeds one; for `Q < 3` it uses the premise `kg`, a floor of three calls for the key generation of the candidate (a premise on the keygen of `z`). -/
theorem candidateIdealSecure (z : Service) (okRun : ∀ k, LocalMatches z k)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
    (kg : ∀ h sk, 3 ≤ calls h (candidateRun z .keygen sk))
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → HasCoupling z opponent Q) :
    IdealSecure (candidateRun z) := by
  intro opponent Q hQ
  rw [←normalize]
  by_cases low : 3 ≤ Q
  · by_cases hi : Q-2 ≤ 2^127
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
  rw [security_below_keygen_of (candidateRun z) 3 kg opponent Q (by omega)]
  exact bot_le
#print axioms candidateIdealSecure

theorem candidateSecurity (z : Service) (okRun : ∀ k, LocalMatches z k)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
    (kg : ∀ h sk, 3 ≤ calls h (candidateRun z .keygen sk))
    (coupling : ∀ (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size) (Q : ℕ),
      3 ≤ Q → Q-2 ≤ 2^127 → HasCoupling z opponent Q)
    (layout : ShrincsGolf.Layout) (image : Program → ShrincsGolf.Riscv.Image)
    (hout : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      (evalWithAnswerFn h
        ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input)).output =
        evalWithAnswerFn h (candidateRun z p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : ShrincsGolf.Input _root_.Alias29.U2754.Images.Kept.size p),
      calls h (candidateRun z p input) ≤
        calls h ((⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).run p input)) :
    (⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩ : Submission).Security :=
  security_of_ideal (sub := ⟨_root_.Alias29.U2754.Images.Kept.size, layout, image⟩)
    (candidateIdealSecure z okRun high choose four three other cap1 cap2 pool kg coupling) hout hcalls
#print axioms candidateSecurity
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
