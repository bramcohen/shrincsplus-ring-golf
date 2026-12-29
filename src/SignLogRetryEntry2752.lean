import SignLogRetryChain2752
import SignLogRetryProgress2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Uniform2752.SignRows (AddressStages Stages)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {tree entry v : MachineState} {h : Hash} {mark : Mark} {b : ℕ}
local notation "savedInv" => withMemory entry h (SavedPath.projection tree)

theorem Retry.at_entry
    (agree : AtEntry entry h mark savedInv fun n k _ p w =>
      0 < n → 0 < k →
      Retry.Agreement h w ((program v).S (saltAt entry h n) (answerAt entry h n)) p b) :
    AtEntry entry h mark savedInv fun n k st p w =>
      ∀ stage, paidResult entry h v n p = Sum.inl stage → 0 < n → 0 < k →
        ∃ t y, ExitLink image h w t b ∧ Live' entry h mark savedInv n k y t ∧
          y.1 = (p,stage)::st.1 := by
  apply retry_progress
  intro n k st s live a p sel t pay u w j c run hj hc hit stage fail hn hk
  rw [paidResult,AddressStages.visit,Stages.compose_eval] at fail
  exact (agree n k st s live p sel t pay u w j c run hj hc hit hn hk).failure fail

end Alias29.U2752.SignerLog.Scan.TargetStages
