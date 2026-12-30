import SignLogResumeContinuation2752
import SignLogSplitProgress2752
import SignLogStoppedLink2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {tree entry v w : MachineState} {h : Hash} {mark : Mark} {b : ℕ}
    {stage : Stage}
local notation "savedInv" => withMemory entry h (SavedPath.projection tree)

theorem stopped_failure (stop : MachineState → Prop) (k : ℕ) :
    let e := evalWithAnswerFn h (selfRunUntil image stop k w)
    e.2.steps + 45 ≤ b → e.1.pc = failurePC stage →
    RetryFrame w e.1 → (∀ q, SavedPath.region q → e.1.getMem q = w.getMem q) →
    FailurePrefix h w stage b := by
  intro e room pc fr keep
  exact ⟨e.1,e.2.steps,stopped_link image h stop k w,room,pc,fr,keep⟩

theorem retry_progress
    (path : AtEntry entry h mark savedInv fun n k _ p w =>
      ∀ stage, paidResult entry h v n p = Sum.inl stage → 0 < n → 0 < k →
        FailurePrefix h w stage b) :
    AtEntry entry h mark savedInv fun n k st p w =>
      ∀ stage, paidResult entry h v n p = Sum.inl stage → 0 < n → 0 < k →
        ∃ t y, ExitLink image h w t b ∧ Live' entry h mark savedInv n k y t ∧
          y.1 = (p,stage)::st.1 := by
  intro n k st s live a p sel t pay u w j c run hj hc hit stage fail hn hk
  exact hit.resume_path live
    (path n k st s live p sel t pay u w j c run hj hc hit stage fail hn hk) hn hk

end Alias29.U2752.SignerLog.Scan.TargetStages
