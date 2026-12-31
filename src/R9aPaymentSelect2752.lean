import R9aPaymentFinish2752

/-! Retain the caller and selection through the A5 owner traversal.
See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count)
open Stores.OwnerOffer.Callback (Done Resume)
open SignerLog.Scan.TargetStages.Retry.A5 (receiptBudget OfferAt)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem OfferAgreement.stepReceipt {P : MachineState → MachineState → Prop} {l : Tree} {s u : MachineState} {h : Hash} {p : Place} {L R : ℕ}
    (agree : OfferAgreement s u) (left : Ready l s) (right : Ready l u)
    (loc : OfferAt p s) (otherLoc : OfferAt p u) (small : pad s < 14)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      t.getReg .x10 = 1 → v.getReg .x10 = 1 → P s t ∧ Typed v)
    (again : ∀ t v, Done l s t (h (query s)) → Done l u v (h (query u)) →
      Resume l s t → Resume l u v → slots t + 1 = slots s → pad t < 14 →
      count v = count t → v.getMem 0x18f8 = t.getMem 0x18f8 →
      receiptBudget h p P t v (L + credit t) (R + credit v)) :
    receiptBudget h p P s u (L + credit s) (R + credit u) := by
  have small' : pad u < 14 := by unfold pad; rw [agree.pad]; exact small
  have ls := left.reserve small
  have rs := right.reserve small'
  obtain ⟨t,i,path,li,cheap,fr,sp,first⟩ := left.goodTotal loc h
  obtain ⟨v,j,other,rj,cheap',_,_,second⟩ := right.goodTotal otherLoc h
  have kept : Retained.Kept s t :=
    .of_frame (fun q hq => fr.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1))
  rcases agree.paired first second with ⟨cut,cut'⟩ | ⟨done,done',hit | resume⟩
  · exact ⟨t,v,i,j,path.1,other,.inr ⟨49,49,⟨cut,rfl⟩,cut',sp,fr.lower,fr.counts,kept,
      by omega,by omega⟩⟩
  · obtain ⟨a,b⟩ := select t v done done' hit.1 hit.2
    exact ⟨t,v,i,j,path.1,other,.inl ⟨⟨s,0,i,SignerLog.Scan.TargetStages.Issue.Prefix.refl,path.1,
      ⟨Nat.zero_add _,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,l,left,done,hit.1⟩,a⟩,b,by omega,by omega⟩⟩
  · obtain ⟨back,back',zero⟩ := resume
    obtain ⟨cost,dec,lim⟩ := creditResume left done zero small li cheap
    have cost' := (creditResume right done' ((agree.statusEq h).trans zero) small' rj cheap').1
    obtain ⟨number,pads⟩ := agree.after done done'
    have tail := again t v done done' back back' dec lim number pads
    exact tail.prepend path.1 fr.lower fr.counts kept other (by omega) (by omega)

#print axioms OfferAgreement.stepReceipt

end Alias29.U2752.LogCap.OwnerPass

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit Ready OfferAgreement)
open Stores.OwnerOffer (Tree Pair regs count query words)
open Stores.OwnerOffer.Callback (Done Resume Veto)
open Stores.Owner.Heap (PairedInventory)
open PathWire (Occupied profile Linked MenuLinks Siblings)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
variable {x : Paid} {a b d w u z s t : MachineState} {y : ℕ}
  {h : Stores.Owner.Height} {c : ℕ → ℕ}

theorem Front.offerPairReceipt {L R : ℕ} (f : Front x d w y u z a b)
    (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → OfferReads x s ∧ OfferReads x t)
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      receiptBudget x.h x.p (AtSelection x) i j (L + credit i) (R + credit j)) :
    receiptBudget x.h x.p (AtSelection x) s t (L + credit s) (R + credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree f.pair.offer k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  apply agree.stepReceipt left right (f.offers.1.move k.left) (f.offers.2.move k.right) k.small ml mr
  · intro i j dn dn' hit hit'
    obtain ⟨v,v'⟩ := select i j dn dn' hit hit'
    refine ⟨⟨d,w,y,u,z,a,b,launch,f,ready,t,h,c,k,p,v,
      ⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩⟩,?_⟩
    exact (f.typed (t := i) (v := j) launch init k.left k.right k.lh k.rh
      ⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩ ⟨rs,v'.links,v'.menu,v'.small,v'.bounds,dn',hit'⟩).2
  · intro i j dn dn' back back' dec lim num pads
    apply again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
    · rw [back'.pc,back.pc,p.pass]
    · rw [back'.pos,back.pos,k.lp,k.rp,f.initial.position]
    · omega

#print axioms Front.offerPairReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
