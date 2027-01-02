import SignUpperOfferCode

/-! Budget check, spill to the lower control block and call to the next level. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h : Tree} {s t : MachineState}

def Outside (a : Word) := a.toNat < 0xb2010 ∨ 0xb2070 ≤ a.toNat

theorem count_zero : (count s).zeroExtend 64 = 0 ↔ count s = 0 := by
  constructor
  · intro e
    have z := congrArg BitVec.toNat e
    apply BitVec.eq_of_toNat_eq
    simp at z ⊢
    omega
  · intro x; rw [x]; rfl

theorem check (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if count s = 0 then h.pc 55 else h.pc 2) ∧
      t.getReg .x8 = (count s).zeroExtend 64 ∧ t.getReg .x3 = 0xb2000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ regs t = regs s ∧ t.mem = s.mem := by
  have ok : budget.res.obligs s := by
    simp only [Result.obligs,budget.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ctrl]
    decide
  have eq : s.pc = h.pc 0 := pc.trans (BitVec.add_zero _).symm
  let u := post budget.res s (h.pc 0)
  have val : u.getReg .x8 = (count s).zeroExtend 64 := by
    simp only [u,post,SymState.toState_getReg,budget.res,RegFile.get,E.eval,BinOp.eval,ctrl]
    rfl
  refine ⟨u,run h 0 2 budget (by decide) (by decide) rfl s eq ok,?_,val,ctrl,rfl,rfl,rfl⟩
  change (if u.getReg .x8 == 0 then 0x10dc else 0x1008) + (h.pc 0 - 0x1000) = _
  simp only [val,beq_iff_eq,count_zero]
  split <;> cases h <;> rfl

private theorem spill (pc : s.pc = h.pc 2) (ctrl : s.getReg .x3 = 0xb2000)
    (val : s.getReg .x8 = (count s).zeroExtend 64) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = h.pc 16 ∧
      t.getReg .x11 = s.getMem 0xb2008 ∧ t.getReg .x2 = s.getReg .x2 ∧
      regs t = regs s ∧ saved t = regs s ∧ count t = count s - 1 ∧
      ∀ a, Outside a → t.getMem a = s.getMem a := by
  have ok : save.res.obligs s := by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ctrl]
    decide
  let u := post save.res s (h.pc 2)
  refine ⟨u,run h 2 14 save (by decide) (by decide) rfl s pc ok,?_,?_,rfl,rfl,?_,?_,?_⟩
  · cases h <;> rfl
  · change s.getMem (s.getReg .x3 + 8) = _
    rw [ctrl]; rfl
  · simp only [saved,u,post,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,ctrl]
    rfl
  · have update : u.getMem 0xb2010 =
        replaceWord32 (s.getMem 0xb2010) 0 ((s.getReg .x8 + 18446744073709551615#64).truncate 32) := by
      simp only [u,post,SymState.toState_getMem,save.res,memEval,Addr.eval,E.eval,ctrl]
      rfl
    change extractWord32 (u.getMem 0xb2010) 0 = _
    rw [update,(WordMem.extractWord32_replaceWord32_same _ _).1,val]
    generalize count s = n
    change ((n.setWidth 64 + 18446744073709551615#64).setWidth 32) = n - 1
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
    rfl
  · intro a ha
    apply memEval_frame
    simp only [save.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp only [Addr.eval,E.eval,ctrl] <;> rintro rfl <;> exact absurd ha (by unfold Outside; decide)

private theorem read_pair (pc : s.pc = h.pc 16) (valid : Pair (regs s)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = h.pc 20 ∧ Children s (regs s) t ∧
      t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  have ok : pair.res.obligs s := by
    simp only [Result.obligs,pair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | constructor | exact valid.1.valid _ (by decide) | exact valid.2.valid _ (by decide)
  refine ⟨_,run h 16 4 pair (by decide) (by decide) rfl s pc ok,?_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  cases h <;> rfl

private theorem call (pc : s.pc = h.pc 20) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = h.callback ∧ t.getReg .x1 = h.pc 22 ∧
      t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem ∧
      ∀ z a, Children z a s → Children z a t := by
  have op := CodeAt.sub (code_at h) 20 2 (show 20 + 2 ≤ 58 by decide)
  cases h
  · exact ⟨_,symRun_sound call1 op s pc trivial,rfl,rfl,rfl,rfl,rfl,fun _ _ g => g⟩
  · exact ⟨_,symRun_sound call2 op s pc trivial,rfl,rfl,rfl,rfl,rfl,fun _ _ g => g⟩
  · exact ⟨_,symRun_sound call3 op s pc trivial,rfl,rfl,rfl,rfl,rfl,fun _ _ g => g⟩

structure Called (h : Tree) (s t : MachineState) : Prop where
  pc : t.pc = h.callback
  link : t.getReg .x1 = h.pc 22
  pos : t.getReg .x11 = s.getMem 0xb2008
  inputs : Children s (regs s) t
  state : t.getReg .x2 = s.getReg .x2
  spill : saved t = regs s
  debit : count t = count s - 1
  frame : ∀ a, Outside a → t.getMem a = s.getMem a

theorem submit (pc : s.pc = h.base) (ctrl : s.getReg .x3 = 0xb2000)
    (more : count s ≠ 0) (valid : Pair (regs s)) :
    ∃ t, Steps image s 22 22 t ∧ Called h s t := by
  obtain ⟨a,r,p,v,c,b,g,m⟩ := check pc ctrl
  have n : count a = count s := by unfold count MachineState.getWord32 MachineState.getMem; rw [m]
  obtain ⟨u,q,e,pos,x,regsU,sv,d,f⟩ := spill (p.trans (if_neg more)) c (v.trans (by rw [n]))
  have same : regs u = regs s := regsU.trans g
  obtain ⟨w,i,j,read,l,o,k⟩ := read_pair e (same.symm ▸ valid)
  obtain ⟨t,z,entry,link,y,hx,mem,keep⟩ := call j
  have frame (a' : Word) (ha : Outside a') : u.getMem a' = s.getMem a' := by
    rw [f _ ha,MachineState.getMem,m]; rfl
  have all (a' : Word) : t.getMem a' = u.getMem a' := by
    rw [MachineState.getMem,mem,k]; rfl
  refine ⟨t,((r.trans q).trans i).trans z,entry,link,
    y.trans (l.trans (pos.trans ?_)),?_,hx.trans (o.trans (x.trans b)),?_,?_,
    fun a' ha => (all a').trans (frame a' ha)⟩
  · rw [MachineState.getMem,m]; rfl
  · apply keep
    rw [same] at read
    have out {a' : Word} (ha : Entry a') : Outside a' ∧ Outside (a' + 8) := by
      unfold Entry at ha
      refine ⟨.inr (by omega),.inr ?_⟩
      rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    unfold Children at read
    rw [frame _ (out valid.1).1,frame _ (out valid.1).2,
      frame _ (out valid.2).1,frame _ (out valid.2).2] at read
    exact read
  · rw [← g,← sv]
    simp only [saved,all]
  · rw [← n,← d]
    simp only [count,MachineState.getWord32,all]

end Alias29.U2752.Signer.Scan.Stores.UpperOffer
