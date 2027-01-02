import SignLowerDivide
import SignHT3Strip

/-! An ordinary lower path iteration. The path cursor records
fields already produced by earlier layers as well as this layer. -/
namespace Alias29.U2752.Signer.Scan.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (divmod128_64_spec)
open HT3 (word value low high regs encoded test upper quotient)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

section
open HT3 (dst Written)
variable {l : Layer} {s t : MachineState} {i j k r : Nat} {p : Pairs} {m d : Word}

theorem dst_nat (hk : k ≤ 32) : (dst k).toNat = 0x710e0 - 24*k := by
  rw [dst,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem dst_sub (hk : k < 32) : dst k + 0xffffffffffffffe8#64 = dst (k+1) := by
  have eq : dst k = dst (k+1) + word 24 := by
    rw [dst,dst,word,word,word,← BitVec.ofNat_add]
    congr 1
    omega
  rw [eq,BitVec.add_assoc,show word 24 + 0xffffffffffffffe8#64 = 0#64 from rfl,BitVec.add_zero]

private theorem dst_inc (hk : k < 32) : dst k + 0xfffffffffffffff0#64 = dst (k+1) + 8 := by
  rw [← dst_sub hk,BitVec.add_assoc]; rfl

abbrev write.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r22 := (.bin .add (.reg .x22) (.c 0xffffffffffffffe8#64)) }, [(⟨(some (.reg .x22)), 0xfffffffffffffff0#64⟩, (.reg .x11)), (⟨(some (.reg .x22)), 0xffffffffffffffe8#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x22)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x22)), 0xffffffffffffffe8#64⟩ 8]⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem write : (symRun {} (HT3.part 56 3) 0x1000 3) = some write.res := by rfl
abbrev follow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r17 := (.un (.ld .wu 0) e1), r18 := (.un (.ld .wu 4) e1), r21 := (.bin .add (.reg .x21) (.c 2#64)) }, [], [.valid ⟨(some (.reg .x17)), 16#64⟩ 4, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 20#64⟩ 4]⟩, (.c 0xf8c#64), .jump, 4, 4⟩
theorem follow : (symRun {} (HT3.part 59 3 ++ [0xf81ff06f]) 0x1000 4) = some follow.res := by rfl
abbrev next1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r17 := (.un (.ld .wu 0) e1), r18 := (.un (.ld .wu 4) e1), r21 := (.bin .add (.reg .x21) (.c 2#64)) }, [], [.valid ⟨(some (.reg .x17)), 16#64⟩ 4, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 20#64⟩ 4]⟩, (.c 0xf80#64), .jump, 4, 4⟩
theorem next1 : (symRun {} (HT3.part 59 3 ++ [0xf75ff06f]) 0x1000 4) = some next1.res := by rfl

def record (l : Layer) (r i j : Nat) (p : Pairs) (s : MachineState) :=
  encoded (s.getMem (sibling l r (j+1) p)) (s.getMem (sibling l r (j+1) p+8))
    (modulus l s i j)

private theorem put_words (hk : k < 32) (out : s.getReg .x22 = dst k) :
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

structure Down (l : Layer) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = atOp l 19
  base : s.getReg .x2 = 0x18d0
  child : s.getReg .x17 = chosen l r (j+1) p
  key : s.getReg .x19 = word (route l r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

theorem Loaded.internal (cur : Loaded l r (j+1) p (tab l i) (dst k) s)
    (hi : i < byLayer l 8 9 8) (hj : j < 9) (hk : k < 32) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 671 ∧ c ≤ 686 ∧
      Down l r j p (tab l i) (dst (k+1)) t ∧ Written k (record l r i j p s) s t := by
  have hi' : i < 9 := by cases l <;> simp only [byLayer] at hi <;> omega
  obtain ⟨u,n,q,cap,pc,reg,mem,x,y,d⟩ := cur.chooseMod hi' hj
  obtain ⟨small,bound⟩ := mod_bounds table hi j
  obtain ⟨v,w,c,run,kc,cc,vp,vr,vm,words⟩ := divide pc (x.trans cur.lo) (y.trans cur.hi) d small bound
  have same := vr.trans reg
  simp only [regs,Prod.mk.injEq] at same
  obtain ⟨base,child,key,mask,addr,dest⟩ := same
  have shift := mask.trans cur.mask
  rw [pow_succ,Nat.mul_div_cancel _ (by decide)] at shift
  obtain ⟨valid,step,saved⟩ := put_words hk (dest.trans cur.dest)
  have code : CodeAt image (atOp l 16) (HT3.part 56 3) :=
    shared l 16 3 (by decide) (by intro z; cases z <;> rfl)
  have done := symRun_reloc write rfl code v vp valid
  rw [words] at saved
  refine ⟨_,n+w+3,n+c+3,(q.trans run).trans done,by omega,by omega,
    ⟨?_,base.trans cur.base,child.trans cur.child,key.trans cur.key,shift,
      addr.trans cur.table,step⟩,saved.lo,saved.hi,?_⟩
  · cases l <;> rfl
  · intro a h₁ h₂
    exact (saved.frame a h₁ h₂).trans (congrFun (vm.trans mem) a)

theorem Down.advance (cur : Down l r j p m d s)
    (valid : Cell (chosen l r (j+1) p)) (pair : children s (chosen l r (j+1) p) = p j) :
    ∃ t, Steps image s 4 4 t ∧ Cursor l r j p (m+2) d t ∧ t.mem = s.mem := by
  have code : CodeAt image (atOp l 19) (HT3.part 59 3 ++ [back l]) := by
    have h := CodeAt.sub (body_at l) 19 4 (by cases l <;> decide)
    cases l <;> exact h
  have ok : follow.res.obligs s := by
    unfold Cell at valid
    simp only [Result.obligs,follow.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur.child,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  let u := follow.res.st.toState s (descend l)
  have go : Steps image s 4 4 u := by
    cases l
    · exact symRun_reloc follow rfl code s cur.pc ok
    · exact symRun_reloc next1 rfl code s cur.pc ok
    · exact symRun_reloc follow rfl code s cur.pc ok
  refine ⟨u,go,⟨rfl,cur.base,?_,?_,cur.key,cur.mask,?_,cur.dest⟩,rfl⟩
  · change (children s (s.getReg .x17)).1 = _
    rw [cur.child,pair]
  · change (children s (s.getReg .x17)).2 = _
    rw [cur.child,pair]
  · change s.getReg .x21 + 2 = _
    rw [cur.table]

#print axioms Loaded.internal
#print axioms Down.advance

end

/-! Iterate the exact sibling and division steps. The strip grows
backwards and preserves both the active tree and earlier fields. -/

section
open HT3 (dst Written)
variable {l : Layer} {s t u : MachineState} {r i j k : Nat} {p : Pairs}

def Frame (k : Nat) (s t : MachineState) : Prop :=
  ∀ x, x.toNat < 0x70de0 ∨ (dst k).toNat ≤ x.toNat → t.getMem x = s.getMem x

private theorem frameAt {v : Word × Word} (out : Written k v s t) (hk : k < 32) : Frame k s t := by
  have a := dst_nat (k := k) (by omega)
  have b := dst_nat (k := k+1) hk
  intro x hx
  apply out.frame x
  · intro e; rw [e] at hx; omega
  · intro e
    rw [e,BitVec.toNat_add,b,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)] at hx
    omega

theorem Frame.read (frame : Frame k s t) (hk : k ≤ 32) {a : Word} (cell : Cell a) :
    t.getMem a = s.getMem a ∧ t.getMem (a+8) = s.getMem (a+8) ∧
      t.getMem (a+16) = s.getMem (a+16) := by
  have := dst_nat hk
  unfold Cell at cell
  refine ⟨frame _ (.inr (by omega)),frame _ (.inr ?_),frame _ (.inr ?_)⟩
  · rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl]
    omega
  · rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl]
    omega

theorem Frame.trail (frame : Frame k s t) (hk : k ≤ 32) (tr : Trail l r p s) : Trail l r p t := by
  refine ⟨tr.child,tr.other,?_⟩
  intro j hj
  rw [children,(frame.read hk (tr.child _ hj)).2.2]
  exact tr.next _ hj

theorem Frame.modAt_eq (frame : Frame k s t) (hk : k ≤ 32) (l : Layer) (hi : i < 9) :
    modAt l t i = modAt l s i := by
  have bound : 0xffb300 ≤ modBase l := by cases l <;> decide
  unfold modAt MachineState.getHalfword
  rw [frame _ (.inr ?_)]
  rw [alignToDword_toNat,tab_nat l hi,dst_nat hk]
  omega

theorem Frame.table (frame : Frame k s t) (hk : k ≤ 32) (ok : Table l s) : Table l t := by
  intro i hi
  have h : i < 9 := by cases l <;> simp only [byLayer] at hi <;> omega
  rw [frame.modAt_eq hk l h]
  exact ok i hi

theorem Frame.record_eq (frame : Frame k s t) (hk : k ≤ 32) (tr : Trail l r p s)
    (hi : i < 9) (hj : j < depth l r) : record l r i j p t = record l r i j p s := by
  have keep := frame.read hk (tr.other _ hj)
  unfold record modulus
  rw [frame.modAt_eq hk l hi,keep.1,keep.2.1]

theorem Frame.more (f : Frame k s t) (g : Frame (k+1) t u) (hk : k < 32) : Frame k s u := by
  intro x hx
  have := dst_nat (k := k) (by omega)
  have := dst_nat (k := k+1) hk
  exact (g x (by omega)).trans (f x hx)

def Strip (l : Layer) (r i k j : Nat) (p : Pairs) (s t : MachineState) : Prop :=
  ∀ q, q < j →
    (t.getMem (dst (k+q+1)), t.getMem (dst (k+q+1)+8)) = record l r (i+q) (j-(q+1)) p s

theorem iterate_framed (j : Nat) (cur : Cursor l r j p (tab l i) (dst k) s)
    (sum : i+j = depth l r) (room : k+j ≤ 32) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*j+9 ∧ c ≤ 699*j+9 ∧
      Loaded l r 0 p (tab l (i+j)) (dst (k+j)) t ∧ Frame k s t ∧ HT3.PathFrame s t ∧ Strip l r i k j p s t := by
  induction j generalizing i k s with
  | zero =>
    obtain ⟨t,n,run,cap,endState,mem⟩ := cur.load (Nat.zero_le _) (tr.other _ (Nat.zero_le _))
    refine ⟨_,_,_,run,by omega,by omega,endState,?_,fun x _ _ => congrFun mem x,?_⟩
    · intro x _
      exact congrFun mem x
    · intro q h; omega
  | succ j ih =>
    have bound := depth_bound l r
    have total : depth l r ≤ byLayer l 8 9 8 := by unfold depth; split <;> cases l <;> decide
    have hj : j < depth l r := by omega
    obtain ⟨v,n,load,cap,state,mem⟩ := cur.load hj (tr.other _ hj)
    have same : Frame k s v := fun x _ => congrFun mem x
    obtain ⟨w,m,c,body,lim,clim,down,out⟩ := state.internal (by omega) (by omega) (by omega)
      (same.table (by omega) table)
    have write : Written k (record l r i j p s) s w := by
      rw [← same.record_eq (by omega) tr (by omega : i < 9) hj]
      exact ⟨out.lo,out.hi,fun x a b => (out.frame x a b).trans (congrFun mem x)⟩
    have kept := frameAt write (by omega)
    obtain ⟨u,step,again,unchanged⟩ := down.advance (tr.child _ hj) ((kept.trail (by omega) tr).next _ hj)
    rw [tab_next] at again
    have now : Frame k s u := fun x hx => (congrFun unchanged x).trans (kept x hx)
    obtain ⟨t,a,b,tail,ac,bc,last,rest,preserved,strip⟩ := ih again (by omega) (by omega)
      (now.trail (by omega) tr) (now.table (by omega) table)
    rw [show i+1+j = i+j.succ by omega,show k+1+j = k+j.succ by omega] at last
    refine ⟨_,n+m+4+a,n+c+4+b,((load.trans body).trans step).trans tail,by omega,by omega,
      last,now.more rest (by omega),?_,?_⟩
    · intro x high away
      obtain ⟨lo,hi⟩ := away k (by omega)
      exact (preserved x high away).trans ((congrFun unchanged x).trans (write.frame x lo hi))
    intro q hq
    cases q with
    | zero =>
      have size := dst_nat (k := k+1) (by omega)
      have le : (dst (k+1)).toNat ≤ (dst (k+1)+8).toNat := by
        rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.add_zero,rest _ (.inr le_rfl),rest _ (.inr le)]
      exact Prod.ext ((congrFun unchanged _).trans write.lo) ((congrFun unchanged _).trans write.hi)
    | succ q =>
      have tailEq := strip q (by omega)
      rw [show k+1+q = k+q.succ by omega,show i+1+q = i+q.succ by omega,
        now.record_eq (by omega) tr (by omega : i+q.succ < 9) (by omega : j-(q+1) < depth l r)] at tailEq
      rw [show j.succ-(q.succ+1) = j-(q+1) by omega]
      exact tailEq

theorem iterate (j : Nat) (cur : Cursor l r j p (tab l i) (dst k) s)
    (sum : i+j = depth l r) (room : k+j ≤ 32) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 684*j+9 ∧ c ≤ 699*j+9 ∧
      Loaded l r 0 p (tab l (i+j)) (dst (k+j)) t ∧ Frame k s t ∧ Strip l r i k j p s t := by
  obtain ⟨t,n,c,go,cap,cycles,last,frame,_,strip⟩ := iterate_framed j cur sum room tr table
  exact ⟨t,n,c,go,cap,cycles,last,frame,strip⟩

#print axioms iterate_framed
#print axioms iterate

end

end Alias29.U2752.Signer.Scan.Lower
