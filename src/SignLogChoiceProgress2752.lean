import SignLogOwnerChoice2752
import SignLogChoicePair2752
import SignLogResumeHigh2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan
open Attached (revealSteps advanceCost)
open Attached.Route (Request Ring)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {v w old decoded : MachineState} {p : Place} {r : Salt}
    {a : BitVec 256} {n k b b3 b2 b1 b0 : ℕ}

theorem all_choices (req : Request retryExtra old decoded p n k .ht2 w)
    (third : Reports h v w .ht2 0 p (0,0,0,p.2.2.2) (0,0,p.2.2) b3)
    (second : ∀ t s, Request retryExtra old decoded p n k .ht1 s → readTarget s = t →
      Reports h v s .ht1 t p (0,0,p.2.2) (0,p.2) b2)
    (first : ∀ t s, Request retryExtra old decoded p n k .ht0 s → readTarget s = t →
      Reports h v s .ht0 t p (0,p.2) p b1)
    (last : ∀ t s, Ring retryExtra old decoded p n k s → readTarget s = t →
      OwnerChoice h v s r a p t b0)
    (cost : b3 + (revealSteps .ht2 + advanceCost .ht2 + b2) +
      (revealSteps .ht1 + advanceCost .ht1 + b1) +
      (revealSteps .ht0 + advanceCost .ht0 + b0) + 45 ≤ b)
    (small : b ≤ CYCLE_LIMIT) :
    (((program v).S r a).outcome h p = .inr () → Succeeds image h w b) ∧
      Agreement h w ((program v).S r a) p b :=
  choice_pair (After h old decoded p n k .ht2) (After h old decoded p n k .ht1)
    (After h old decoded p n k .ht0) (third.top req (by omega))
    (fun t _ prev => prev.ht1 (second t) le_rfl (by omega))
    (fun t _ prev => prev.ht0 (first t) le_rfl (by omega))
    (fun t _ prev => prev.choice (last t) le_rfl (by omega)) cost

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry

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

theorem choice_progress (live : Live' entry h mark (retryMemory entry h tree) (n+1) (k+1) st s)
    (hit : HT2Entry entry h st s u w n k (answerAt entry h n) p)
    (both : (((program v).S (saltAt entry h n) (answerAt entry h n)).outcome h p =
      .inr () → Succeeds image h w b) ∧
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
    exact both.1 e

end Alias29.U2752.SignerLog.Scan.TargetStages
