import R9aPaymentReturn2752

/-! The actual owner queries from the ring entry. See PaidQueryLists2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf RiscvZkvm.Rv64
open Issue (ownerStop Endpoint)
open Issue.Opening (Typed)
set_option autoImplicit false

theorem Front.ownerRingTrace {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) :
    ∃ t n, good x.h ownerStop (.leaf x.p) s t n ∧ Endpoint image ownerStop t ∧
      n ≤ 700000000 ∧ (t.pc = 0x8ce8 ∨ issued t = true) := by
  obtain ⟨z,v,i,j,actual,_,out⟩ := f.receipts launch ready rows
  rcases out with ⟨⟨q,_,_,_,_,_,selected⟩,_,room,_⟩ | ⟨k,_,cut,_,_,_,_,_,room,_⟩
  · have offer := AtSelection.offer selected
    obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
    have typed : Typed z := ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
    obtain ⟨t,k,pre,trace,last,success,cap⟩ := packed x.h z typed
    have quiet : good x.h ownerStop (.leaf x.p) z t k := ⟨pre,[],trace,by simp⟩
    exact ⟨t,i+k,goodTrans _ _ _ _ _ _ _ _ actual quiet,last,by omega,.inr success⟩
  · obtain ⟨t,pre,trace,pc,_,_,_⟩ := ownerCut x.h z k cut.1
    have quiet : good x.h ownerStop (.leaf x.p) z t (k-45) := ⟨pre,[],trace,by simp⟩
    exact ⟨t,i+(k-45),goodTrans _ _ _ _ _ _ _ _ actual quiet,.inl (.inl pc),room,.inl pc⟩

#print axioms Front.ownerRingTrace
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
