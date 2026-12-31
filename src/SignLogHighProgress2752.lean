import SignLogSplitProgress2752
import SignLogResumeHigh2752
import SignLogRetryPair2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.SignRows (AddressStages Stages)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {entry tree s u w v : MachineState} {h : Hash} {mark : Mark}
    {st : St} {n k b : ℕ} {p : Place}

theorem high_progress (live : Live' entry h mark (retryMemory entry h tree) (n+1) (k+1) st s)
    (hit : HT2Entry entry h st s u w n k (answerAt entry h n) p)
    (both : Issue.Agreement h w v (saltAt entry h n) (answerAt entry h n) p b ∧
      Retry.Agreement h w ((program v).S (saltAt entry h n) (answerAt entry h n)) p b) :
    progress entry h mark (retryMemory entry h tree) n k st.1 p w b
      (paidResult entry h v n p) := by
  rw [paidResult,AddressStages.visit,Stages.compose_eval]
  cases e : ((program v).S (saltAt entry h n) (answerAt entry h n)).outcome h p with
  | inl f =>
    intro hn hk
    exact hit.resume_path_high live (both.2.failure e) hn hk
  | inr val =>
    cases val
    obtain ⟨x,y,z,ok⟩ := Issue.flags _ e
    obtain ⟨same,limit⟩ := both.1 x y z
    apply (Issue.chain_link h w).success _ limit
    apply Issue.succeeds
    rw [same.issued_eq]
    exact Issue.owner_issue (v := v) (r := saltAt entry h n) (a := answerAt entry h n)
      (p := p) ok

end Alias29.U2752.SignerLog.Scan.TargetStages
