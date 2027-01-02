import SignLogHeadChain2752
namespace Alias29.U2752.LogHeads.Append
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

open scoped Classical

theorem compare (site : Site im) (pc : s.pc = 0x3c78) (atNode : s.getReg .x16 = p)
    (node : Node p) :
    ∃ t k, Steps im s k k t ∧ k ≤ 5 ∧ Same s t ∧
      t.getReg .x16 = p ∧ t.getReg .x17 = s.getReg .x17 ∧
      t.pc = if Different s p then 0x3c8c else 0x3ca8 := by
  let a := s.setPC 0x3c7c
  have test : Steps im s 1 1 a := by
    refine one (m := .branch .eq .x16 .x0 40) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
    simp only [Micro.exec,CmpOp.eval,atNode,show s.getReg .x0 = 0 from rfl,
      beq_iff_eq,if_neg node.nonzero,pc]
    rfl
  let b := (a.setReg .x19 (s.getMem p)).setPC 0x3c80
  have lo : Steps im a 1 1 b := by
    refine one (m := .load .d .x19 .x16 0#64) (CodeAt.fetch_at site 1 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show a.getReg .x16 = p from atNode,
      LoadKind.width,if_pos node.low]
    rfl
  let c := b.setPC (if s.getMem p = s.getReg .x13 then 0x3c84 else 0x3c8c)
  have check : Steps im b 1 1 c := by
    refine one (m := .branch .ne .x19 .x13 12) (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if s.getMem p != s.getReg .x13 then 0x3c8c else 0x3c84)) = _
    simp only [bne_iff_ne,ne_eq,ite_not] <;> rfl
  have front := (test.trans lo).trans check
  by_cases low : s.getMem p = s.getReg .x13
  · have here : c.pc = 0x3c84 := by unfold c; exact if_pos low
    let d := (c.setReg .x19 (s.getMem (p+8))).setPC 0x3c88
    have hi : Steps im c 1 1 d := by
      refine one (m := .load .d .x19 .x16 8) (CodeAt.fetch_at site 3 _ rfl c here) rfl rfl ?_
      rw [Micro.exec,show c.getReg .x16 = p from atNode,LoadKind.width,if_pos node.high,here]
      rfl
    let e := d.setPC (if s.getMem (p+8) = s.getReg .x15 then 0x3ca8 else 0x3c8c)
    have last : Steps im d 1 1 e := by
      refine one (m := .branch .eq .x19 .x15 32) (CodeAt.fetch_at site 4 _ rfl d rfl) rfl rfl ?_
      change some (d.setPC (if s.getMem (p+8) == s.getReg .x15 then 0x3ca8 else 0x3c8c)) = _
      simp only [beq_iff_eq] <;> rfl
    refine ⟨e,5,(front.trans hi).trans last,by decide,⟨?_,rfl⟩,atNode,rfl,?_⟩
    · intro r hr
      cases r <;> first | rfl | exact absurd hr (by unfold clobber; decide)
    · change (if s.getMem (p+8) = s.getReg .x15 then (0x3ca8:Word) else 0x3c8c) = _
      unfold Different
      split_ifs <;> first | rfl | tauto
  · have diff : Different s p := Or.inl low
    refine ⟨c,3,front,by decide,⟨?_,rfl⟩,atNode,rfl,?_⟩
    · intro r hr
      cases r <;> first | rfl | exact absurd hr (by unfold clobber; decide)
    · rw [if_pos diff]
      exact if_neg low

theorem miss (site : Site im) (pc : s.pc = 0x3ca8) :
    Steps im s 1 1 (s.setPC ((s.getReg .x1 + 624) &&& ~~~1#64)) := by
  exact one (m := .jalr .x0 .x1 624) (CodeAt.fetch_at site 12 _ rfl s pc) rfl rfl rfl

theorem insert (site : Site im) (pc : s.pc = 0x3c78) (zero : s.getReg .x16 = 0)
    (arg : s.getReg .x18 = q) (valid : accessValid q 4 = true) :
    Steps im s 3 3 ((s.setWord32 q ((s.getReg .x8).truncate 32)).setPC
      ((s.getReg .x1 + 44) &&& ~~~1#64)) := by
  let a := s.setPC 0x3ca0
  have test : Steps im s 1 1 a := by
    refine one (m := .branch .eq .x16 .x0 40) (CodeAt.fetch_at site 0 _ rfl s pc) rfl rfl ?_
    rw [Micro.exec,zero,pc]
    rfl
  let b := (a.setWord32 q ((s.getReg .x8).truncate 32)).setPC 0x3ca4
  have store : Steps im a 1 1 b := by
    refine one (m := .store .w .x18 .x8 0#64) (CodeAt.fetch_at site 10 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show a.getReg .x18 = q from arg,
      StoreKind.width,if_pos valid]
    rfl
  have ret : Steps im b 1 1 (b.setPC ((b.getReg .x1 + 44) &&& ~~~1#64)) :=
    one (m := .jalr .x0 .x1 44) (CodeAt.fetch_at site 11 _ rfl b rfl) rfl rfl rfl
  exact (test.trans store).trans ret
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {im : Image} {s t u : MachineState} {p q endSlot : Word} {xs : List Word} {r : Nat}

open scoped Classical

theorem debit (site : Site im) (pc : s.pc = 0x3c8c)
    (count : s.getReg .x17 = BitVec.ofNat 64 (r+1)) (small : r < 256) :
    ∃ t, Steps im s 2 2 t ∧ Same s t ∧ t.getReg .x16 = s.getReg .x16 ∧
      t.getReg .x17 = BitVec.ofNat 64 r ∧ t.pc = if r = 0 then 0x3ca8 else 0x3c94 := by
  let a := (s.setReg .x17 (BitVec.ofNat 64 r)).setPC 0x3c90
  have sub : Steps im s 1 1 a := by
    refine one (m := .alu .x17 .add (.reg .x17) (.imm 18446744073709551615))
      (CodeAt.fetch_at site 5 _ rfl s pc) rfl rfl ?_
    change some ((s.setReg .x17 (s.getReg .x17 + 18446744073709551615)).setPC (s.pc + 4)) = _
    rw [count,BitVec.ofNat_add,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + 18446744073709551615 = 0#64 from rfl,BitVec.add_zero,pc]
    rfl
  let b := a.setPC (if r = 0 then 0x3ca8 else 0x3c94)
  have branch : Steps im a 1 1 b := by
    refine one (m := .branch .eq .x17 .x0 24) (CodeAt.fetch_at site 6 _ rfl a rfl) rfl rfl ?_
    have eq : BitVec.ofNat 64 r = 0 ↔ r = 0 := by
      rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by omega),show (0:Word).toNat = 0 from rfl]
    change some (a.setPC (if BitVec.ofNat 64 r == 0 then 0x3ca8 else 0x3c94)) = _
    simp only [beq_iff_eq,eq] <;> rfl
  refine ⟨b,sub.trans branch,⟨?_,rfl⟩,rfl,rfl,rfl⟩
  intro x hx
  cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)

theorem follow (site : Site im) (pc : s.pc = 0x3c94)
    (atNode : s.getReg .x16 = p) (node : Node p) (count : s.getReg .x17 = BitVec.ofNat 64 r) :
    ∃ t, Steps im s 3 3 t ∧ Same s t ∧ Cursor t (p+28) r := by
  let a := (s.setReg .x18 (p+28)).setPC 0x3c98
  have link : Steps im s 1 1 a := by
    refine one (m := .alu .x18 .add (.reg .x16) (.imm 28))
      (CodeAt.fetch_at site 7 _ rfl s pc) rfl rfl ?_
    change some ((s.setReg .x18 (s.getReg .x16 + 28)).setPC (s.pc + 4)) = _
    rw [atNode,pc]
    rfl
  let b := (a.setReg .x16 (pointer s (p+28))).setPC 0x3c9c
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x16 .x16 28) (CodeAt.fetch_at site 8 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,show a.getReg .x16 = p from atNode,LoadKind.width,if_pos node.link]
    rfl
  have jump : Steps im b 1 1 (b.setPC 0x3c78) :=
    by
      refine one (m := .jal .x0 (0xffffffffffffffdc:Word)) (CodeAt.fetch_at site 9 _ rfl b rfl) rfl rfl ?_
      rw [Micro.exec,show b.pc = 0x3c9c from rfl]
      rfl
  refine ⟨_,(link.trans load).trans jump,⟨?_,rfl⟩,rfl,rfl,rfl,count⟩
  intro x hx
  cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)
end
section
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
end
end Alias29.U2752.LogHeads.Append
