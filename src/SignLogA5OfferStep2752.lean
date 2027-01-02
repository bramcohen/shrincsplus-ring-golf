import SignLogA5Credit2752

/-! Paired budget at an owner offer. See SignLogA5Credit2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count)
open Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.Scan.TargetStages.Retry.A5 (pairBudgetFor OwnerBlockRun OfferAt)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem OfferAgreement.step {P : MachineState → Prop} {l : Tree} {s u : MachineState} {h : Hash} {p : Place} {L R : ℕ}
    (agree : OfferAgreement s u) (left : Ready l s) (right : Ready l u)
    (loc : OfferAt p s) (otherLoc : OfferAt p u) (small : pad s < 14)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ t v, Stores.OwnerOffer.Callback.Done l s t (h (query s)) → Stores.OwnerOffer.Callback.Done l u v (h (query u)) →
      t.getReg .x10 = 1 → v.getReg .x10 = 1 → P t ∧ Typed v)
    (again : ∀ t v, Stores.OwnerOffer.Callback.Done l s t (h (query s)) → Stores.OwnerOffer.Callback.Done l u v (h (query u)) →
      Resume l s t → Resume l u v → slots t + 1 = slots s → pad t < 14 →
      count v = count t → v.getMem 0x18f8 = t.getMem 0x18f8 →
      pairBudgetFor P h p t v (L + credit t) (R + credit v)) :
    pairBudgetFor P h p s u (L + credit s) (R + credit u) := by
  have small' : pad u < 14 := by unfold pad; rw [agree.pad]; exact small
  have ls := left.reserve small
  have rs := right.reserve small'
  obtain ⟨t,i,path,li,cheap,fr,sp,first⟩ := left.goodTotal loc h
  obtain ⟨v,j,other,rj,cheap',_,_,second⟩ := right.goodTotal otherLoc h
  have kept : Retained.Kept s t :=
    .of_frame (fun q hq => fr.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1))
  rcases agree.paired first second with ⟨cut,cut'⟩ | ⟨done,done',hit | resume⟩
  · exact ⟨t,v,i,j,path,other,.inr ⟨49,49,cut,cut',sp,fr.lower,fr.counts,kept,
      by omega,by omega⟩⟩
  · obtain ⟨a,b⟩ := select t v done done' hit.1 hit.2
    exact ⟨t,v,i,j,path,other,.inl ⟨a,b,by omega,by omega⟩⟩
  · obtain ⟨back,back',zero⟩ := resume
    obtain ⟨cost,dec,lim⟩ := creditResume left done zero small li cheap
    have cost' := (creditResume right done' ((agree.statusEq h).trans zero) small' rj cheap').1
    obtain ⟨number,pads⟩ := agree.after done done'
    have tail := again t v done done' back back' dec lim number pads
    exact tail.prepend path fr.lower fr.counts kept other (by omega) (by omega)

/-- An actual offer either terminates or passes its decremented credit to the tail. -/
theorem OfferAgreement.stepBlocks {P : MachineState → Prop} {l : Tree} {s u : MachineState}
    {h : Hash} {p : Place} {B : ℕ}
    (agree : OfferAgreement s u) (left : Ready l s) (right : Ready l u)
    (loc : OfferAt p s) (otherLoc : OfferAt p u) (small : pad s < 14)
    (select : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      t.getReg .x10 = 1 → v.getReg .x10 = 1 → P t)
    (again : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      Resume l s t → Resume l u v → slots t + 1 = slots s → pad t < 14 →
      count v = count t → v.getMem 0x18f8 = t.getMem 0x18f8 →
      OwnerBlockRun P h p t (B+slots t)) :
    OwnerBlockRun P h p s (B+slots s) := by
  obtain ⟨t,i,path,li,cheap,spent,fr,sp,first⟩ := left.goodTotalBlocks loc h
  obtain ⟨v,_,_,_,_,_,_,_,second⟩ := right.goodTotalBlocks otherLoc h
  have pos := left.positive
  have kept : Retained.Kept s t :=
    .of_frame (fun q hq => fr.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1))
  rcases agree.paired first second with ⟨cut,_⟩ | ⟨done,done',hit|resume⟩
  · exact ⟨t,i,1,path,by omega,.inr ⟨49,cut,sp,fr.lower,fr.counts,kept⟩⟩
  · exact ⟨t,i,1,path,by omega,.inl (select t v done done' hit.1 hit.2)⟩
  · obtain ⟨back,back',zero⟩ := resume
    have lim := (creditResume left done zero small li cheap).2.2
    obtain ⟨number,pads⟩ := agree.after done done'
    have tail := again t v done done' back back' spent lim number pads
    exact (tail.prepend path fr.lower fr.counts kept).weaken (by omega)

#print axioms OfferAgreement.stepBlocks

#print axioms OfferAgreement.step
end Alias29.U2752.LogCap.OwnerPass
