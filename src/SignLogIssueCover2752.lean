import SignLogSplitProgress2752
import SignLogIssue2752

/-! See SignLogBootCover2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Alias29.U2752.Signer.Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {sk : SecretKey} {m : Message} {entry v : MachineState}
    {h : Hash} {mark : Mark} {inv : Invariant} {b : ℕ}

theorem issue_of_agreement (start : Started sk m h v)
    (clean : AtEntry entry h mark inv fun n _ _ p _ =>
      Reached h ((program v).S (saltAt entry h n) (answerAt entry h n)) p)
    (compare : AtEntry entry h mark inv fun n _ _ p w =>
      Issue.Agreement h w v (saltAt entry h n) (answerAt entry h n) p b) :
    AtEntry entry h mark inv fun n _ _ p w =>
      paidResult entry h v n p = Sum.inr () → Succeeds image h w b := by
  intro n k st s live a p sel t pay u w j c run hj hc hit issued
  have reached := clean n k st s live p sel t pay u w j c run hj hc hit
  have same := compare n k st s live p sel t pay u w j c run hj hc hit
  apply Issue.from_ht2 start reached same
  rw [start.visit_eq reached]
  exact issued

#print axioms issue_of_agreement
end
end Alias29.U2752.SignerLog.Scan.TargetStages
