import SignLogA5Held2752
import SignLogOwnerLive2752

/-! A paired owner callback needs only the two occupied root labels.
See SignLogA5OfferPair2752.md. -/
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

def Paid.caller (x : Paid) := OwnerFinish.tree (PathWire.owner (profile x.p))

structure Station (o : Tree) (s : MachineState) : Prop where
  pc : s.pc = o.base
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = o.link
  stack : s.getReg .x2 = 0x18d0

structure OfferReads (x : Paid) (s : MachineState) : Prop where
  links : Linked (profile x.p) x.rowIndex s
  menu : MenuLinks (tip x.rowIndex (x.paths s) s)
  small : Siblings (profile x.p) x.rowIndex (x.paths s) s
  bounds : menuBounds (tip x.rowIndex (x.paths s) s)

structure Roots (h : Stores.Owner.Height) (c : ℕ → ℕ) (s t : MachineState) : Prop where
  inv : PairedInventory h c s t
  first : Occupied h c s (s.getReg .x17)
  second : Occupied h c s (s.getReg .x18)
  left : t.getReg .x17 = s.getReg .x17
  right : t.getReg .x18 = s.getReg .x18
  pass : (regs t).pass = (regs s).pass
  twins : (regs t).twins = (regs s).twins

variable {x : Paid} {a b d w u z s t : MachineState} {y : ℕ}
  {h : Stores.Owner.Height} {c : ℕ → ℕ}

theorem Roots.agree (p : Roots h c s t) (base : OfferBase a b) (k : Held a b s t) :
    Pair (regs s) ∧ Pair (regs t) ∧ OfferAgreement s t := by
  have first := p.first.entry p.inv.left
  have second := p.second.entry p.inv.left
  refine ⟨⟨first,second⟩,?_,?_⟩
  · change Stores.OwnerOffer.Entry (t.getReg .x17) ∧ Stores.OwnerOffer.Entry (t.getReg .x18)
    rw [p.left,p.right]
    exact ⟨first,second⟩
  have now : OfferBase s t :=
    ⟨(k.right 4328 (by decide)).trans
        (base.tag.trans (k.left 4328 (by decide)).symm),
      (k.right 4320 (by decide)).trans (base.pos.trans (k.left 4320 (by decide)).symm),
      (k.right 0x18f0 (by decide)).trans (base.target.trans (k.left 0x18f0 (by decide)).symm)⟩
  have veto : Veto t ↔ Veto s := by unfold Veto; rw [p.pass,p.twins]
  have f := now.offer (p.inv.live.label _ p.first) (p.inv.live.label _ p.second) veto
  refine ⟨?_,now.target,k.pads,k.number,veto⟩
  have eq : words t = words s := by
    funext i
    match i with
    | 0 => rw [words,words,f.tag]
    | 1 => rw [words,words,f.pos]
    | 2 => rw [words,words,p.left]; exact congrArg Prod.fst f.left
    | 3 => rw [words,words,p.left]; exact congrArg Prod.snd f.left
    | 4 => rw [words,words,p.right]; exact congrArg Prod.fst f.right
    | 5 => rw [words,words,p.right]; exact congrArg Prod.snd f.right
    | _+6 => rfl
  rw [query,query,eq]

theorem Front.offerPair {P : MachineState → MachineState → Prop} {L R : ℕ} (f : Front x d w y u z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → (OfferReads x s ∧ OfferReads x t) ∧ (Issue.Opening.Typed i → P i j))
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      pairBudgetFor P x.h x.p i j (L + credit i) (R + credit j)) :
    pairBudgetFor P x.h x.p s t (L + credit s) (R + credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree f.pair.offer k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  apply agree.step left right (f.offers.1.move k.left) (f.offers.2.move k.right) k.small ml mr
  · intro i j dn dn' hit hit'
    obtain ⟨⟨v,v'⟩,cert⟩ := select i j dn dn' hit hit'
    have both := f.typed (t := i) (v := j) launch init k.left k.right k.lh k.rh
      ⟨ls,v.links,v.menu,v.small,v.bounds,dn,hit⟩ ⟨rs,v'.links,v'.menu,v'.small,v'.bounds,dn',hit'⟩
    exact ⟨cert both.1,both.2⟩
  · intro i j dn dn' back back' dec lim num pads
    apply again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
    · rw [back'.pc,back.pc,p.pass]
    · rw [back'.pos,back.pos,k.lp,k.rp,f.initial.position]
    · omega

/- ReaderPhysicalCross2752.md. Only the first seek, position and offer inputs
are shared. The successful openings use independent owner path indices. -/
structure Cross (x : Paid) (d w : MachineState) (y : ℕ) (u z a b : MachineState) : Prop where
  left : ∃ b₀, Front x d w y u z a b₀
  right : ∃ (X : Paid) D W Y U Z A, X.p = x.p ∧ Front X D W Y U Z A b ∧ nextBank .ht0 X.v
  offer : OfferBase a b
  position : b.getMem 0x100008 = a.getMem 0x100008

def AllReads (x : Paid) (t : MachineState) : Prop :=
  ∀ X : Paid, X.p = x.p → OfferReads X t

theorem Front.cross (f : Front x d w y u z a b) (init : nextBank .ht0 x.v) :
    Cross x d w y u z a b :=
  ⟨⟨b,f⟩,⟨x,d,w,y,u,z,a,rfl,f,init⟩,f.pair.offer,f.initial.position⟩

theorem Cross.offers (f : Cross x d w y u z a b) : OfferAt x.p a ∧ OfferAt x.p b := by
  obtain ⟨_,l⟩ := f.left
  obtain ⟨X,_,_,_,_,_,_,place,r,_⟩ := f.right
  exact ⟨l.offers.1,place ▸ r.offers.2⟩

theorem Cross.offerPair {P : MachineState → MachineState → Prop} {L R : ℕ} (f : Cross x d w y u z a b)
    (launch : Launch x d w) (_init : nextBank .ht0 x.v)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → (OfferReads x s ∧ AllReads x t) ∧ (Issue.Opening.Typed i → P i j))
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      pairBudgetFor P x.h x.p i j (L + credit i) (R + credit j)) :
    pairBudgetFor P x.h x.p s t (L + credit s) (R + credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree f.offer k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  apply agree.step left right (f.offers.1.move k.left) (f.offers.2.move k.right) k.small ml mr
  · intro i j dn dn' hit hit'
    obtain ⟨⟨v,v'⟩,cert⟩ := select i j dn dn' hit hit'
    obtain ⟨_,first⟩ := f.left
    have ring := first.ringFields (profile x.p)
    have bounds := first.sources launch ring k.left
      (v.bounds.opening (k.lh.next first.choicesAtSeek))
    have one := ((first.saved launch).menu k.left).typed (hash := x.h)
      (first.header k.left) dn hit ls v.links v.menu v.small (bounds.ranges _)
    obtain ⟨X,_,_,_,_,_,_,place,second,bank⟩ := f.right
    have reads := v' X place
    have ring' := second.ringFields (profile X.p)
    have caller : x.caller = X.caller := by unfold Paid.caller; rw [place]
    rw [caller] at dn'
    have two := (second.pair.prepared.move k.right).typed (hash := x.h) rs reads.links
      reads.menu reads.small (second.modelFields ring' k.right)
      (reads.bounds.opening (k.rh.next (second.isolated.next bank))) dn' hit'
    exact ⟨cert one,two⟩
  · intro i j dn dn' back back' dec lim num pads
    apply again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
    · rw [back'.pc,back.pc,p.pass]
    · rw [back'.pos,back.pos,k.lp,k.rp,f.position]
    · omega

#print axioms Front.cross
#print axioms Cross.offers
#print axioms Cross.offerPair
#print axioms Roots.agree
#print axioms Front.offerPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
