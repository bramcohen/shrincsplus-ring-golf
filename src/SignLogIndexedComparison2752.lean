import SignLogIndexedChoice2752
import SignLogIndexedReports2752
import SignLogOwnerOutcome2752

/-! The three lower report budgets and paired owner stop suffice for
an indexed comparison. See SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached.Route (Request Ring)
open Uniform2752.Digest (Place)
open LogCap (ComparedVisit HasCounts)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem compared_visit {old decoded v w : MachineState} {h : Hash} {p : Place}
    {n k : ℕ} {r : Salt} {a : BitVec 256}
    (req : Request retryExtra old decoded p n k .ht2 w)
    (third : Reports h v w .ht2 0 p (0,0,0,p.2.2.2) (0,0,p.2.2) (reportSteps .ht2))
    (second : ∀ t s, Request retryExtra old decoded p n k .ht1 s → readTarget s = t →
      Reports h v s .ht1 t p (0,0,p.2.2) (0,p.2) (reportSteps .ht1))
    (first : ∀ t s, Request retryExtra old decoded p n k .ht0 s → readTarget s = t →
      Reports h v s .ht0 t p (0,p.2) p (reportSteps .ht0))
    (last : ∀ t s, Ring retryExtra old decoded p n k s → readTarget s = t →
      PairedStop h s (ownerStart v r a p t) 700000000)
    (counts : ∀ f, ((program v).S r a).outcome h p = .inl f → HasCounts (runPrefix h w f).1) :
    ComparedVisit h w ((program v).S r a) p 2794000000 := by
  have both := all_choices (b := 2794000000) (b0 := 700000000) (r := r) (a := a)
    req third second first (fun t s ring hit => (last t s ring hit).choice)
    (by decide +kernel) (by decide +kernel)
  exact ⟨both.1,both.2,counts⟩

#print axioms compared_visit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
