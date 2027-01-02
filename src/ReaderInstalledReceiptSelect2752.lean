import ReaderInstalledOrderBudget2752
import ReaderInstalledFill2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §§41, 51. -/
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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed (LoggedAt)

def LinkedSelection (x : Paid) (v t : MachineState) : Prop :=
  AtSelection x v t ∧ LoggedAt x v

theorem Front.linkedOfferPairReceipt {L R : ℕ} (f : Front x d w y u z a b)
    (launch : Launch x d w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → OfferReads x s ∧ OfferReads x t)
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      orderBudget x.h x.p x.caller (LinkedSelection x) i j (L + credit i) (R + credit j)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) s t (L + credit s) (R + credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree f.pair.offer k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  apply agree.stepOrder left right (f.offers.1.move k.left) (f.offers.2.move k.right) k.small ml mr
  · intro i j dn dn' hit hit'
    obtain ⟨v,v'⟩ := select i j dn dn' hit hit'
    refine ⟨⟨⟨d,w,y,u,z,a,b,launch,f,ready,t,h,c,k,p,v,
      ⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩⟩,
      ⟨d,w,y,u,z,a,b,t,f,launch,logged,k⟩⟩,?_⟩
    exact (f.typed (t := i) (v := j) launch init k.left k.right k.lh k.rh
      ⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩ ⟨rs,v'.links,v'.menu,v'.small,v'.bounds,dn',hit'⟩).2
  · intro i j dn dn' back back' dec lim num pads
    apply again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
    · rw [back'.pc,back.pc,p.pass]
    · rw [back'.pos,back.pos,k.lp,k.rp,f.initial.position]
    · omega

#print axioms Front.linkedOfferPairReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
