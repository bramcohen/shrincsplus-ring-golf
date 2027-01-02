import SignLogA5Front2752
import SignLogA5TopTarget2752
import SignLogA5Credit2752
import SignLogA5OfferStep2752
import SignLogOwnerLive2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogCap.OwnerPass (slots pad credit)
theorem FreshCounters.amount {s : MachineState} (c : FreshCounters s) :
    slots s = 1150000 ∧ pad s = 0 ∧ credit s = 158869778 := by
  rw [credit,slots,pad,c.1,c.2]
  decide

theorem modelTable (x : Paid) (y : ℕ) : HasCounts (model x y) := by
  apply allCounts.preserve x.hasCounts
  intro q hq
  have bound := hq.bounds
  have mem : (install (decode (pay x.v x.r x.a x.p)) y
      (Attached.Route.cursor x.p .ht0 + Attached.Route.depth x.p .ht0)
      (Attached.afterReveal .ht0)).getMem q = (decode (pay x.v x.r x.a x.p)).getMem q := by
    simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
    iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]
  refine mem.trans ((Stores.attached_frame' (t := pay x.v x.r x.a x.p) rfl rfl
    (paid_decode x.v x.r x.a x.p).1 q ?_).trans ?_)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at bound <;> exact absurd bound (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]

theorem Front.tables {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) : HasCounts a ∧ HasCounts b := by
  refine ⟨counts _ _ f.table f.counts,allCounts.preserve (modelTable x y) ?_⟩
  intro q hq
  have := hq.bounds
  exact f.pair.second.storage q (.inl (.inl (.inl (by omega))))
end

section
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogCap.OwnerPass (pad credit offerFrame)
open Attached.Route (OwnerInputs)
open Stores.OwnerOffer (count Outside)
open Stores.OwnerOffer.Callback (Away)
structure Held (a b s t : MachineState) : Prop where
  left : OwnerInputs a s
  right : OwnerInputs b t
  lh : highFrame a s
  rh : highFrame b t
  ltables : HasCounts s
  rtables : HasCounts t
  number : count t = count s
  pads : t.getMem 0x18f8 = s.getMem 0x18f8
  small : pad s < 14
  lp : s.getMem 0x100008 = a.getMem 0x100008
  rp : t.getMem 0x100008 = b.getMem 0x100008

variable {a b s t l r : MachineState}

theorem Front.held {x : Paid} {d w u z : MachineState} {y : ℕ}
    (f : Front x d w y u z a b) : Held a b a b :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    f.tables.1,f.tables.2,f.fresh.2.1.trans f.fresh.1.1.symm,
    f.fresh.2.2.trans f.fresh.1.2.symm,by rw [f.fresh.1.amount.2.1]; decide,rfl,rfl⟩

structure Preserved (s l : MachineState) : Prop where
  low : OwnerInputs s l
  high : highFrame s l
  tables : countFrame s l
  pos : l.getMem 0x100008 = s.getMem 0x100008

theorem Held.move (h : Held a b s t) (p : Preserved s l) (q : Preserved t r)
    (number : count r = count l) (pads : r.getMem 0x18f8 = l.getMem 0x18f8)
    (lim : pad l < 14) : Held a b l r :=
  ⟨h.left.trans p.low,h.right.trans q.low,
    fun i hi => (p.high i hi).trans (h.lh i hi),fun i hi => (q.high i hi).trans (h.rh i hi),
    counts _ _ h.ltables p.tables,counts _ _ h.rtables q.tables,number,pads,lim,
    p.pos.trans h.lp,q.pos.trans h.rp⟩

theorem Preserved.callback (p : offerFrame s l) : Preserved s l :=
  ⟨p.low,p.high,p.counts,p 0x100008 (by unfold Away Outside; decide) (by decide)⟩

structure OwnerQuiet (s l : MachineState) : Prop extends Preserved s l where
  number : count l = count s
  pads : l.getMem 0x18f8 = s.getMem 0x18f8

theorem OwnerQuiet.cost (p : OwnerQuiet s l) : credit l = credit s := by
  unfold credit LogCap.OwnerPass.slots pad
  rw [p.number,p.pads]

theorem Held.quiet (h : Held a b s t) (p : OwnerQuiet s l) (q : OwnerQuiet t r) : Held a b l r := by
  apply h.move p.toPreserved q.toPreserved (q.number.trans (h.number.trans p.number.symm))
    (q.pads.trans (h.pads.trans p.pads.symm))
  unfold pad
  rw [p.pads]
  exact h.small
end

section
open Alias29.U2752.LogCap.OwnerPass (slots credit Ready OfferAgreement)
open Stores.OwnerOffer (Tree Pair regs count query words)
open Stores.OwnerOffer.Callback (Done Resume Veto)
open Stores.Owner.Heap (PairedInventory)
open PathWire (Occupied profile Linked MenuLinks Siblings)
open OwnerCodec (tip)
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

theorem Front.offerPair {P : MachineState → Prop} {L R : ℕ} (f : Front x d w y u z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → (OfferReads x s ∧ OfferReads x t) ∧ (Issue.Opening.Typed i → P i))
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
end

#print axioms Front.offerPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
