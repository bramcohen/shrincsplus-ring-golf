import SignOwnerPathDivide

/-! One iteration writes a pair of words and then tests the shifted
mask. The last iteration still writes both quotient limbs. -/
namespace Alias29.U2752.Signer.Scan.OwnerPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (word regs dst Written)
open Lower (Cell children Pairs write follow)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {l : Height} {s t u : MachineState} {i j k r : Nat} {p : Pairs} {m d : Word}

theorem dst_nat (hk : k ≤ 38) : (dst k).toNat = 0x710e0 - 24*k := by
  rw [dst,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem dst_sub (hk : k < 38) : dst k + 0xffffffffffffffe8#64 = dst (k+1) := by
  have eq : dst k = dst (k+1) + word 24 := by
    rw [dst,dst,word,word,word,← BitVec.ofNat_add]
    congr 1
    omega
  rw [eq,BitVec.add_assoc,show word 24 + 0xffffffffffffffe8#64 = 0#64 from rfl,BitVec.add_zero]

private theorem dst_inc (hk : k < 38) : dst k + 0xfffffffffffffff0#64 = dst (k+1) + 8 := by
  rw [← dst_sub hk,BitVec.add_assoc]; rfl

private theorem put_words (hk : k < 38) (out : s.getReg .x22 = dst k) :
    write.res.obligs s ∧ (write.res.toState s).getReg .x22 = dst (k+1) ∧
    Written k (s.getReg .x10,s.getReg .x11) s (write.res.toState s) := by
  have size := dst_nat (k := k+1) hk
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Result.obligs,write.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,out,dst_sub hk,
      dst_inc hk,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,
      BitVec.toNat_add,size,show (8 : Word).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : 0x710e0 - 24*(k+1) + 8 < 2^64)]
    omega
  · change s.getReg .x22 + 0xffffffffffffffe8#64 = _
    rw [out,dst_sub hk]
  · simp only [Result.toState_getMem,write.res,memEval,Addr.eval,E.eval,out,dst_sub hk,dst_inc hk]
    rw [if_neg (by simp),if_true]
  · simp only [Result.toState_getMem,write.res,memEval,Addr.eval,E.eval,out,dst_sub hk,dst_inc hk]
    rw [if_true]
  · intro x a b
    apply Result.toState_getMem_frame
    simp only [write.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,out,dst_sub hk,dst_inc hk]
    · exact b
    · exact a

structure Down (l : Height) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = if j = 0 then atOp l 24 else atOp l 20
  base : s.getReg .x2 = 0x18d0
  child : s.getReg .x17 = chosen r j p
  other : s.getReg .x18 = sibling r j p
  key : s.getReg .x19 = word r
  mask : s.getReg .x20 = word (2^j/2)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

private theorem branch (pc : s.pc = atOp l 19) (mask : s.getReg .x20 = word (2^j/2))
    (hj : j ≤ top l) :
    Steps image s 1 1 (s.setPC (if j = 0 then atOp l 24 else atOp l 20)) := by
  have code : CodeAt image (atOp l 19) [0x000a0a63] :=
    shared l 19 1 (by intro a; cases a <;> rfl) (by decide)
  have op : fetch image s = some (.base (.BEQ .x20 .x0 20)) := (code.fetch s pc).trans rfl
  have zero : word (2^j/2) = 0 ↔ j = 0 := by
    have cap : j ≤ 5 := hj.trans (bound l).2
    interval_cases j <;> decide
  refine .step op ?_ (.refl _)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,mask,
    show s.getReg .x0 = 0 by rfl,beq_iff_eq,zero]
  split_ifs <;> cases l <;> rfl

theorem Loaded.emit (cur : Loaded l r j p (tab l i) (dst k) s)
    (hi : i ≤ top l) (hj : j ≤ top l) (hk : k < 38) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 658 ∧ c ≤ 664 ∧
      Down l r j p (tab l i) (dst (k+1)) t ∧ Written k (record l r i j p s) s t := by
  obtain ⟨v,n,c,run,nc,cc,vp,same,other,mem,words⟩ := cur.divide hi table
  simp only [regs,Prod.mk.injEq] at same
  obtain ⟨base,child,key,mask,addr,dest⟩ := same
  obtain ⟨valid,step,saved⟩ := put_words hk (dest.trans cur.dest)
  have code : CodeAt image (atOp l 16) (HT3.part 56 3) :=
    shared l 16 3 (by intro z; cases z <;> rfl) (by decide)
  have put := symRun_reloc write rfl code v vp valid
  let w := write.res.st.toState v (write.res.pc.eval v + (atOp l 16 - 0x1000))
  have wp : w.pc = atOp l 19 := by cases l <;> rfl
  have done := branch wp (mask.trans cur.mask) hj
  rw [words] at saved
  refine ⟨_,n+3+1,c+3+1,(run.trans put).trans done,by omega,by omega,
    ⟨rfl,base.trans cur.base,child.trans cur.child,other.trans cur.other,key.trans cur.key,
      mask.trans cur.mask,addr.trans cur.table,step⟩,saved.lo,saved.hi,?_⟩
  intro a h₁ h₂
  exact (saved.frame a h₁ h₂).trans (congrFun mem a)

theorem Down.advance (cur : Down l r (j+1) p m d s)
    (valid : Cell (chosen r (j+1) p)) (pair : children s (chosen r (j+1) p) = p j) :
    ∃ t, Steps image s 4 4 t ∧ Cursor l r j p (m+2) d t ∧ t.mem = s.mem := by
  have code : CodeAt image (atOp l 20) (HT3.part 59 3 ++ [0xf81ff06f]) :=
    shared l 20 4 (by intro z; cases z <;> rfl) (by decide)
  have ok : follow.res.obligs s := by
    unfold Cell at valid
    simp only [Result.obligs,follow.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur.child,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have go := symRun_reloc follow rfl code s (cur.pc.trans (if_neg (Nat.succ_ne_zero j))) ok
  have shift := cur.mask
  rw [pow_succ,Nat.mul_div_cancel _ (by decide)] at shift
  refine ⟨_,go,⟨?_,cur.base,?_,?_,cur.key,shift,?_,cur.dest⟩,rfl⟩
  · cases l <;> rfl
  · change (children s (s.getReg .x17)).1 = _
    rw [cur.child,pair]
  · change (children s (s.getReg .x17)).2 = _
    rw [cur.child,pair]
  · change s.getReg .x21 + 2 = _
    rw [cur.table]

end Alias29.U2752.Signer.Scan.OwnerPath
