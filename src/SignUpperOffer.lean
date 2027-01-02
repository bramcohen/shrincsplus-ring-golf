import SignUpperOfferCode
import SignUpperOfferCall

namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

section
variable {h : Tree} {s t u : MachineState}

structure Same (s t : MachineState) : Prop where
  ctrl : t.getReg .x3 = 0xb2000
  state : t.getReg .x2 = s.getReg .x2
  snapshot : regs t = regs s
  mem : t.mem = s.mem

theorem Same.trans (f : Same s t) (g : Same t u) : Same s u :=
  ⟨g.ctrl,g.state.trans f.state,g.snapshot.trans f.snapshot,g.mem.trans f.mem⟩

theorem Same.ra (f : Same s t) (ra : s.getMem 0xb2000 = h.link) :
    t.getMem 0xb2000 = h.link := by
  rw [MachineState.getMem,f.mem]; exact ra

theorem Same.count (f : Same s t) : UpperOffer.count t = UpperOffer.count s := by
  unfold UpperOffer.count MachineState.getWord32 MachineState.getMem; rw [f.mem]

structure Restored (s t : MachineState) : Prop where
  ctrl : t.getReg .x3 = 0xb2000
  state : t.getReg .x2 = s.getReg .x2
  snapshot : regs t = saved s
  mem : t.mem = s.mem

theorem Restored.thenSame (f : Restored s t) (g : Same t u) : Restored s u :=
  ⟨g.ctrl,g.state.trans f.state,g.snapshot.trans f.snapshot,g.mem.trans f.mem⟩

theorem Restored.ra (f : Restored s t) (ra : s.getMem 0xb2000 = h.link) :
    t.getMem 0xb2000 = h.link := by
  rw [MachineState.getMem,f.mem]; exact ra

theorem Restored.count (f : Restored s t) : UpperOffer.count t = UpperOffer.count s := by
  unfold UpperOffer.count MachineState.getWord32 MachineState.getMem; rw [f.mem]

theorem miss_return (pc : s.pc = h.pc 55)
    (ctrl : s.getReg .x3 = 0xb2000) (ra : s.getMem 0xb2000 = h.link) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = h.link ∧ t.getReg .x10 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem := by
  have a := run h 55 1 miss (by decide) (by decide) rfl s pc trivial
  have p : (post miss.res s (h.pc 55)).pc = h.pc 56 := by cases h <;> rfl
  obtain ⟨t,b,c,x,r,y,m,_⟩ := return_run p ctrl ra
  exact ⟨_,a.trans b,c,x,y,r,m⟩

private theorem reload (pc : s.pc = h.pc 22) :
    ∃ t, Steps image s 14 14 t ∧
      t.pc = (if s.getReg .x10 = 4 then h.pc 56 else h.pc 36) ∧
      t.getReg .x10 = s.getReg .x10 ∧ Restored s t := by
  refine ⟨_,run h 22 14 restore (by decide) (by decide) rfl s pc trivial,?_,rfl,
    ⟨rfl,rfl,rfl,rfl⟩⟩
  simp only [post,SymState.toState_pc,restore.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq]
  have e : s.getReg .x10 + 18446744073709551612#64 = 0#64 ↔ s.getReg .x10 = 4 := by
    change s.getReg .x10 + 18446744073709551612#64 = (4 : Word) + 18446744073709551612#64 ↔ _
    exact BitVec.add_left_inj _
  simp only [e]
  split <;> cases h <;> rfl

theorem stop (pc : s.pc = h.pc 22) (ra : s.getMem 0xb2000 = h.link)
    (halt : s.getReg .x10 = 4) :
    ∃ t, Steps image s 16 16 t ∧ t.pc = h.link ∧ t.getReg .x10 = 4 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = saved s ∧ t.mem = s.mem := by
  obtain ⟨u,r,p,x,f⟩ := reload pc
  obtain ⟨t,q,k,b,d,a,m,_⟩ := return_run (p.trans (if_pos halt)) f.ctrl (f.ra ra)
  exact ⟨_,r.trans q,k,b.trans (x.trans halt),a.trans f.state,d.trans f.snapshot,m.trans f.mem⟩

theorem non_stop (pc : s.pc = h.pc 22) (go : s.getReg .x10 ≠ 4) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = (if s.getReg .x10 = 0 then h.pc 37 else h.pc 47) ∧
      Restored s t := by
  obtain ⟨u,r,p,x,f⟩ := reload pc
  have q := run h 36 1 status (by decide) (by decide) rfl u (p.trans (if_neg go)) trivial
  refine ⟨_,r.trans q,?_,⟨f.ctrl,f.state,f.snapshot,f.mem⟩⟩
  simp only [post,SymState.toState_pc,status.res,E.eval,CmpOp.eval,bne_iff_ne,x]
  change (if s.getReg .x10 ≠ 0 then 0x102c else 0x1004) + (h.pc 36 - 0x1000) = _
  split_ifs <;> first | contradiction | (cases h <;> rfl)

theorem choose (pc : s.pc = h.pc 47) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t k, Steps image s k k t ∧ k = (if (regs s).pass = 0 then 2 else 1) ∧
      t.pc = (if (regs s).pass = 0 ∧ (regs s).twins ≠ 0 then h.pc 55 else h.pc 49) ∧
      Same s t := by
  have r := run h 47 1 batch (by decide) (by decide) rfl s pc trivial
  let v := post batch.res s (h.pc 47)
  have p : v.pc = if (regs s).pass = 0 then h.pc 48 else h.pc 49 := by
    simp only [v,post,SymState.toState_pc,batch.res,E.eval,CmpOp.eval,bne_iff_ne]
    change (if (regs s).pass ≠ 0 then 0x1008 else 0x1004) + (h.pc 47 - 0x1000) = _
    split_ifs <;> first | contradiction | (cases h <;> rfl)
  by_cases b : (regs s).pass = 0
  · have q := run h 48 1 twin (by decide) (by decide) rfl v (p.trans (if_pos b)) trivial
    refine ⟨_,2,r.trans q,(if_pos b).symm,?_,⟨ctrl,rfl,rfl,rfl⟩⟩
    simp only [post,SymState.toState_pc,twin.res,E.eval,CmpOp.eval,bne_iff_ne,b,true_and]
    change (if (regs s).twins ≠ 0 then 0x101c else 0x1004) + (h.pc 48 - 0x1000) = _
    split <;> cases h <;> rfl
  · exact ⟨v,1,r,(if_neg b).symm,p.trans ((if_neg b).trans (if_neg (fun z => b z.1)).symm),
      ⟨ctrl,rfl,rfl,rfl⟩⟩

theorem select_pair (pc : s.pc = h.pc 49) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = h.link) (valid : Pair (regs s)) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = h.link ∧ t.getReg .x10 = 1 ∧ Children s (regs s) t ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem := by
  have ok : selected.res.obligs s := by
    simp only [Result.obligs,selected.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | constructor | exact valid.1.valid _ (by decide) | exact valid.2.valid _ (by decide)
  have r := run h 49 6 selected (by decide) (by decide) rfl s pc ok
  have p : (post selected.res s (h.pc 49)).pc = h.pc 56 := by cases h <;> rfl
  obtain ⟨t,q,k,b,d,a,m,g⟩ := return_run p ctrl ra
  exact ⟨t,r.trans q,k,b,g _ _ ⟨rfl,rfl,rfl,rfl⟩,a,d,m⟩
end

variable {h : Tree} {s t u : MachineState}

/-- An exhausted pre-call budget needs no child pointer assumptions. -/
theorem exhausted (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000)
    (ra : s.getMem 0xb2000 = h.link) (none : count s = 0) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = h.link ∧ t.getReg .x10 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem := by
  obtain ⟨a,r,p,_,c,b,g,m⟩ := check pc ctrl
  have link : a.getMem 0xb2000 = h.link := by rw [MachineState.getMem,m]; exact ra
  obtain ⟨v,q,e,x,y,z,n⟩ := miss_return (p.trans (if_pos none)) c link
  exact ⟨_,r.trans q,e,x,y.trans b,z.trans g,n.trans m⟩

/-- The first pass can veto an accepted callback when there were twins. -/
theorem veto (pc : s.pc = h.pc 22) (ra : s.getMem 0xb2000 = h.link)
    (go : s.getReg .x10 ≠ 4) (yes : s.getReg .x10 ≠ 0)
    (twins : (saved s).pass = 0 ∧ (saved s).twins ≠ 0) :
    ∃ t, Steps image s 20 20 t ∧ t.pc = h.link ∧ t.getReg .x10 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = saved s ∧ t.mem = s.mem := by
  obtain ⟨u,r,p,g⟩ := non_stop pc go
  obtain ⟨v,k,q,c,b,f⟩ := choose (p.trans (if_neg yes)) g.ctrl
  rw [g.snapshot,if_pos twins.1] at c
  rw [g.snapshot,if_pos twins] at b
  subst k
  have d := g.thenSame f
  obtain ⟨t,i,e,x,y,z,m⟩ := miss_return b d.ctrl (d.ra ra)
  exact ⟨_,(r.trans q).trans i,e,x,y.trans d.state,z.trans d.snapshot,m.trans d.mem⟩

theorem accepted (pc : s.pc = h.pc 22) (ra : s.getMem 0xb2000 = h.link)
    (go : s.getReg .x10 ≠ 4) (yes : s.getReg .x10 ≠ 0)
    (ok : ¬ ((saved s).pass = 0 ∧ (saved s).twins ≠ 0)) (valid : Pair (saved s)) :
    ∃ t k, Steps image s k k t ∧ k = (if (saved s).pass = 0 then 25 else 24) ∧
      t.pc = h.link ∧ t.getReg .x10 = 1 ∧ Children s (saved s) t ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = saved s ∧ t.mem = s.mem := by
  obtain ⟨u,r,p,g⟩ := non_stop pc go
  obtain ⟨v,k,q,c,b,f⟩ := choose (p.trans (if_neg yes)) g.ctrl
  rw [g.snapshot] at c
  rw [g.snapshot,if_neg ok] at b
  have d := g.thenSame f
  obtain ⟨t,i,e,x,children,y,z,m⟩ := select_pair b d.ctrl (d.ra ra) (by rw [d.snapshot]; exact valid)
  refine ⟨_,_,(r.trans q).trans i,?_,e,x,?_,y.trans d.state,z.trans d.snapshot,m.trans d.mem⟩
  · rw [c]; split <;> rfl
  · rw [d.snapshot] at children
    unfold Children MachineState.getMem at children ⊢
    rw [d.mem] at children
    exact children

private theorem check_more (pc : s.pc = h.pc 37) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if count s = 0 then h.pc 55 else h.pc 39) ∧
      Same s t := by
  have ok : remaining.res.obligs s := by
    simp only [Result.obligs,remaining.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ctrl]
    decide
  let u := post remaining.res s (h.pc 37)
  have val : u.getReg .x8 = (count s).zeroExtend 64 := by
    simp only [u,post,SymState.toState_getReg,remaining.res,RegFile.get,E.eval,BinOp.eval,ctrl]
    rfl
  refine ⟨u,run h 37 2 remaining (by decide) (by decide) rfl s pc ok,?_,⟨ctrl,rfl,rfl,rfl⟩⟩
  change (if u.getReg .x8 == 0 then 0x1048 else 0x1008) + (h.pc 37 - 0x1000) = _
  simp only [val,beq_iff_eq,count_zero]
  split <;> cases h <;> rfl

theorem last_declined (pc : s.pc = h.pc 22) (ra : s.getMem 0xb2000 = h.link)
    (no : s.getReg .x10 = 0) (none : count s = 0) :
    ∃ t, Steps image s 20 20 t ∧ t.pc = h.link ∧ t.getReg .x10 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = saved s ∧ t.mem = s.mem := by
  obtain ⟨u,r,p,g⟩ := non_stop pc (by rw [no]; decide)
  obtain ⟨v,q,b,f⟩ := check_more (p.trans (if_pos no)) g.ctrl
  rw [g.count,if_pos none] at b
  have d := g.thenSame f
  obtain ⟨t,i,e,x,y,z,m⟩ := miss_return b d.ctrl (d.ra ra)
  exact ⟨_,(r.trans q).trans i,e,x,y.trans d.state,z.trans d.snapshot,m.trans d.mem⟩

structure Resumed (h : Tree) (s t : MachineState) : Prop where
  pc : t.pc = if (saved s).pass = 0 then h.seek else h.rightOut
  ctrl : t.getReg .x3 = 0xb2000
  state : t.getReg .x2 = s.getReg .x2
  snapshot : regs t = saved s
  hash : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  len : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2040
  pos : t.getMem 0x2008 = s.getMem 0xb2008
  frame : ∀ a, a ≠ 0x2008 → t.getMem a = s.getMem a

/-- On a declined offer with remaining budget, both passes restore
the packet position. Only the first pass executes the jump to seek. -/
theorem resume (pc : s.pc = h.pc 22) (no : s.getReg .x10 = 0) (more : count s ≠ 0) :
    ∃ t k, Steps image s k k t ∧ k = (if (saved s).pass = 0 then 25 else 24) ∧
      Resumed h s t := by
  obtain ⟨u,r,p,g⟩ := non_stop pc (by rw [no]; decide)
  obtain ⟨v,q,b,f⟩ := check_more (p.trans (if_pos no)) g.ctrl
  rw [g.count,if_neg more] at b
  have d := g.thenSame f
  have ok : ports.res.obligs v := by
    simp only [Result.obligs,ports.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,d.ctrl]
    decide
  have port := run h 39 7 ports (by decide) (by decide) rfl v b ok
  let w := post ports.res v (h.pc 39)
  have wpc : w.pc = if (saved s).pass = 0 then h.pc 46 else h.rightOut := by
    simp only [w,post,SymState.toState_pc,ports.res,E.eval,CmpOp.eval,bne_iff_ne]
    have eq : v.getReg .x7 = (saved s).pass := congrArg Snapshot.pass d.snapshot
    rw [eq]
    by_cases pass : (saved s).pass = 0
    · rw [if_pos pass,pass]; cases h <;> rfl
    · rw [if_neg pass,if_pos (show (saved s).pass ≠ 0#64 from pass)]
      cases h <;> rfl
  have pos : w.getMem 0x2008 = s.getMem 0xb2008 := by
    change v.getMem (v.getReg .x3 + 8) = _
    rw [d.ctrl,MachineState.getMem,d.mem]; rfl
  have frame (a : Word) (ha : a ≠ 0x2008) : w.getMem a = s.getMem a := by
    change (if a = 0x2008 then _ else v.getMem a) = _
    rw [if_neg ha,MachineState.getMem,d.mem]; rfl
  by_cases pass : (saved s).pass = 0
  · have op := CodeAt.sub (code_at h) 46 1 (show 46 + 1 ≤ 58 by decide)
    have pc46 := wpc.trans (if_pos pass)
    cases h
    · have a := symRun_sound seek1 op w pc46 trivial
      refine ⟨_,25,((r.trans q).trans port).trans a,(if_pos pass).symm,?_,d.ctrl,d.state,d.snapshot,
        rfl,rfl,rfl,rfl,pos,frame⟩
      rw [if_pos pass]; rfl
    · have a := symRun_sound seek2 op w pc46 trivial
      refine ⟨_,25,((r.trans q).trans port).trans a,(if_pos pass).symm,?_,d.ctrl,d.state,d.snapshot,
        rfl,rfl,rfl,rfl,pos,frame⟩
      rw [if_pos pass]; rfl
    · have a := symRun_sound seek3 op w pc46 trivial
      refine ⟨_,25,((r.trans q).trans port).trans a,(if_pos pass).symm,?_,d.ctrl,d.state,d.snapshot,
        rfl,rfl,rfl,rfl,pos,frame⟩
      rw [if_pos pass]; rfl
  · exact ⟨w,24,(r.trans q).trans port,(if_neg pass).symm,wpc.trans ((if_neg pass).trans
      (if_neg pass).symm),d.ctrl,d.state,d.snapshot,rfl,rfl,rfl,rfl,pos,frame⟩

end Alias29.U2752.Signer.Scan.Stores.UpperOffer
