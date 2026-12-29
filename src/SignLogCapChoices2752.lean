import SignLogOwnerChoice2752
import SignLogChoicePair2752
import SignLogCapFrame2752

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

#print axioms all_choices
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
