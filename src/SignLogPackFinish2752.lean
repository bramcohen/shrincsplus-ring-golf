import SignLogPackValid2752
import SignLogPassAgreement2752

/-! Compare independently valid pack calls. See SignLogPackControl2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u v : MachineState} {h : Hash} {i j b : ℕ}

theorem ValidCall.finish (first : ValidCall u) (second : ValidCall v)
    (left : Prefix image h ownerStop s u i) (right : Prefix image h ownerStop t v j)
    (budget : i + 80440 ≤ b) (small : b ≤ CYCLE_LIMIT)
    (room : j + 80440 ≤ CYCLE_LIMIT) :
    Finish (haltRun h s).1 (haltRun h t).1 ∧ (haltRun h s).2.steps ≤ b := by
  obtain ⟨x,n,px,bx,cx,ok⟩ := first.path h
  obtain ⟨y,m,py,by',cy,ok'⟩ := second.path h
  exact (PairEnd.accept cx cy ok ok').finish (left.trans px) (right.trans py)
    (by omega) (by omega) (by omega)

theorem ValidCall.success (first : ValidCall u)
    (left : Prefix image h ownerStop s u i) (budget : i + 80441 ≤ b)
    (small : b ≤ CYCLE_LIMIT) : Succeeds image h s b := by
  obtain ⟨x,n,px,bx,cx,ok⟩ := first.path h
  have path := (left.trans px).trans (packed cx ok)
  have endAt : Endpoint image ownerStop (packedState x) := Or.inr ⟨packed_op x,rfl⟩
  obtain ⟨state,cost⟩ := owner_result path endAt (by omega)
  refine (halt_link h s).success (b := 1) ?_ (by omega)
  apply succeeds
  rw [state,issued,packed_op]
  rfl

#print axioms ValidCall.finish
#print axioms ValidCall.success
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
