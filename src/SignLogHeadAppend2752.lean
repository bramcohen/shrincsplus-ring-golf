import SignLogHeadFollow2752

/-! See docs/reduction/SignLogHeadAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

open scoped Classical

structure Outcome (s t : MachineState) (d : Word) (xs : List Word) (r : Nat) : Prop where
  regs : RegsPreserved clobber s t
  saved : Accept s xs r → t.pc = (s.getReg .x1 + 44) &&& ~~~1#64 ∧
    t.mem = (s.setWord32 d ((s.getReg .x8).truncate 32)).mem
  miss : ¬Accept s xs r → t.pc = (s.getReg .x1 + 624) &&& ~~~1#64 ∧ t.mem = s.mem

theorem Outcome.pre {ys : List Word} {k : Nat} (a : Same s t)
    (ok : Accept s ys k ↔ Accept t xs r) (b : Outcome t u endSlot xs r) :
    Outcome s u endSlot ys k := by
  have link := a.regs .x1 (by unfold clobber; decide)
  refine ⟨fun x hx => (b.regs x hx).trans (a.regs x hx),?_,?_⟩
  · intro good
    obtain ⟨pc,mem⟩ := b.saved (ok.mp good)
    rw [link] at pc
    refine ⟨pc,mem.trans ?_⟩
    rw [a.regs .x8 (by unfold clobber; decide)]
    simp only [WordMem.setWord32_eq,MachineState.setMem,MachineState.getMem,a.mem]
  · intro bad
    obtain ⟨pc,mem⟩ := b.miss (mt ok.mpr bad)
    rw [link] at pc
    exact ⟨pc,mem.trans a.mem⟩

theorem stop (site : Site im) (atMiss : t.pc = 0x3ca8) (same : Same s t)
    (bad : ¬Accept s xs r) (d : Word) :
    ∃ u, Steps im t 1 1 u ∧ Outcome s u d xs r := by
  refine ⟨_,miss site atMiss,fun x hx => MachineState.getReg_setPC.trans (same.regs x hx),
    fun ok => (bad ok).elim,fun _ => ⟨?_,same.mem⟩⟩
  change (t.getReg .x1 + 624) &&& ~~~1#64 = _
  rw [same.regs .x1 (by unfold clobber; decide)]

theorem accept_cons : Accept s (p::xs) (r+1) ↔ Different s p ∧ Accept s xs r := by
  simp only [Accept,List.length_cons,Nat.succ_lt_succ_iff,List.forall_mem_cons]
  tauto

theorem walk (site : Site im) (chain : Chain s q xs endSlot) (cur : Cursor s q r)
    (lo : 0 < r) (hi : r ≤ 256) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10*r ∧ Outcome s t endSlot xs r := by
  induction xs generalizing s q r with
  | nil =>
    cases chain with
    | nil valid zero =>
      have ok : Accept s [] r := ⟨lo,by simp⟩
      refine ⟨_,3,insert site cur.1 (cur.2.2.1.trans zero) cur.2.1 valid,by omega,
        fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩,fun bad => (bad ok).elim⟩
  | cons p xs ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases chain with
      | cons valid read node tail =>
        obtain ⟨v,k,cmp,le,same,ptr,count,pos⟩ :=
          compare site cur.1 (cur.2.2.1.trans read) node
        by_cases diff : Different s p
        · rw [if_pos diff] at pos
          obtain ⟨w,sub,keep,ptr',count',nextPC⟩ :=
            debit (r := r) site pos (count.trans cur.2.2.2) (by omega)
          by_cases last : r = 0
          · rw [if_pos last] at nextPC
            have bad : ¬Accept s (p::xs) (r+1) := by
              intro ok
              have n := (accept_cons.mp ok).2.1
              omega
            obtain ⟨t,ret,out⟩ := stop site nextPC (same.trans keep) bad endSlot
            exact ⟨_,_,(cmp.trans sub).trans ret,by omega,out⟩
          rw [if_neg last] at nextPC
          obtain ⟨a,jump,fwd,cursor⟩ := follow site nextPC (ptr'.trans ptr) node count'
          have all := (same.trans keep).trans fwd
          obtain ⟨t,j,rest,cost,out⟩ := ih (tail.keep all.mem) cursor (by omega) (by omega)
          have ok : Accept s (p::xs) (r+1) ↔ Accept a xs r := by
            rw [accept_cons,all.accept,and_iff_right diff]
          exact ⟨_,_,((cmp.trans sub).trans jump).trans rest,by omega,out.pre all ok⟩
        · rw [if_neg diff] at pos
          have bad : ¬Accept s (p::xs) (r+1) := fun h => diff (accept_cons.mp h).1
          obtain ⟨t,ret,out⟩ := stop site pos same bad endSlot
          exact ⟨_,_,cmp.trans ret,by omega,out⟩

theorem append (site : Site im) (chain : Chain s q xs endSlot) (cur : Cursor s q 256) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2560 ∧ Outcome s t endSlot xs 256 :=
  walk site chain cur (by decide) le_rfl

end Alias29.U2752.LogHeads.Append
