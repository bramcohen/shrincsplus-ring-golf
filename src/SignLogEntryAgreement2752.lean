import SignLogChainAgreement2752
import SignLogCountedProgress2752

/-! Provide the successful comparison at the paid entry. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {entry tree v : MachineState} {h : Hash} {mark : Mark} {a b : ℕ}
local notation "invS" => scanMemory entry h tree

theorem Room.paid_bound (room : Room a b) : b ≤ CYCLE_LIMIT := by
  unfold Room at room
  omega

theorem paid_of_paths (room : Room a b)
    (clean : AtEntry entry h mark invS fun n _ _ p _ =>
      Reached h ((program v).S (saltAt entry h n) (answerAt entry h n)) p)
    (success : AtEntry entry h mark invS fun n _ _ p w =>
      Issue.OnSuccess h w v (saltAt entry h n) (answerAt entry h n) p b)
    (fail : AtEntry entry h mark invS fun n k _ p w =>
      ∀ f, paidResult entry h v n p = Sum.inl f → 0 < n → 0 < k → FailurePrefix h w f b) :
    PaidChecks entry h mark tree v b := by
  refine ⟨clean,?_,fail⟩
  intro n k st s live ans p sel t pay u w j c run hj hc hit
  exact (success n k st s live p sel t pay u w j c run hj hc hit).agreement room.paid_bound

#print axioms Room.paid_bound
#print axioms paid_of_paths
end Alias29.U2752.SignerLog.Scan.TargetStages
