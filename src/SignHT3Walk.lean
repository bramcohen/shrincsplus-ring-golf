import SignHT3Top
import SignHT3Divide

/-! The ordinary internal edges of the HT3 walk, after the separate
top quotient. Read a halfword at each edge, replacing it by one at
the last internal edge, and write the two encoded limbs backwards. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

abbrev testLast.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 1#64) }, [], []⟩, (.ite .ne (.reg .x20) (.c 1#64) (.c 0x1be8#64) (.c 0x1be4#64)), .branch, 2, 2⟩
theorem testLast : (symRun {} (part 37 2) 0x1bdc 2) = some testLast.res := by rfl
abbrev useOne.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 1#64) }, [], []⟩, (.c 0x1be8#64), .fuel, 1, 1⟩
theorem useOne : (symRun {} (part 39 1) 0x1be4 1) = some useOne.res := by rfl
abbrev put.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r22 := (.bin .add (.reg .x22) (.c 0xffffffffffffffe8#64)) }, [(⟨(some (.reg .x22)), 0xfffffffffffffff0#64⟩, (.reg .x11)), (⟨(some (.reg .x22)), 0xffffffffffffffe8#64⟩, (.reg .x10))], [.valid ⟨(some (.reg .x22)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x22)), 0xffffffffffffffe8#64⟩ 8]⟩, (.c 0x1c34#64), .fuel, 3, 3⟩
theorem put : (symRun {} (part 56 3) 0x1c28 3) = some put.res := by rfl

def tab (i : Nat) := word (0xffb362 + 2*i)
def dst (i : Nat) := word (0x710e0 - 24*i)
def modAt (s : MachineState) (i : Nat) := (s.getHalfword (tab i)).zeroExtend 64
def Table (s : MachineState) := ∀ i, i < 7 → 0 < (modAt s i).toNat
def modulus (s : MachineState) (i j : Nat) : Word := if j = 0 then 1 else modAt s i

variable {s t : MachineState} {r i j : Nat}

theorem tab_nat (hi : i < 7) : (tab i).toNat = 0xffb362 + 2*i := by
  rw [tab,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem dst_nat (hi : i ≤ 7) : (dst i).toNat = 0x710e0 - 24*i := by
  rw [dst,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem tab_next (i : Nat) : tab i + 2 = tab (i+1) := by
  rw [tab,tab,word,word,Nat.mul_add,← Nat.add_assoc, BitVec.ofNat_add (0xffb362+2*i) (2*1)]
  rfl

private theorem loadMod {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1bd8) (hi : i < 7) (base : s.getReg .x21 = tab i) :
    Steps im s 1 1 ((s.setReg .x12 (modAt s i)).setPC 0x1bdc) := by
  have code : CodeAt im 0x1bd8 [0x000ad603] := CodeAt.sub block 36 1 (by decide)
  have op : fetch im s = some (.base (.LHU .x12 .x21 0)) := (code.fetch s pc).trans rfl
  have valid : accessValid (tab i) 2 = true := by
    simp only [accessValid,rangeValid,MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, tab_nat hi]
    omega
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .load .hu .x12 .x21 0#64) rfl, Micro.exec, base, BitVec.add_zero,
    LoadKind.width, if_pos valid, pc]
  rfl

private theorem last {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1bdc) (hj : j < 8)
    (mask : s.getReg .x20 = word (2^j)) (entry : s.getReg .x12 = modAt s i) :
    ∃ t n, Steps im s n n t ∧ n ≤ 3 ∧ t.pc = 0x1be8 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = modulus s i j := by
  have a : CodeAt im 0x1bdc (part 37 2) := CodeAt.sub block 37 2 (by decide)
  have b : CodeAt im 0x1be4 (part 39 1) := CodeAt.sub block 39 1 (by decide)
  have go := symRun_sound testLast a s pc True.intro
  let u := testLast.res.toState s
  have dest : u.pc = if j = 0 then 0x1be4 else 0x1be8 := by
    change (if (s.getReg .x20 != 1) then 0x1be8#64 else 0x1be4) = _
    rw [mask]
    interval_cases j <;> rfl
  by_cases done : j = 0
  · have run := symRun_sound useOne b u (dest.trans (if_pos done)) True.intro
    exact ⟨_,3,go.trans run,by decide,rfl,rfl,rfl,rfl,rfl,by rw [modulus,if_pos done]; rfl⟩
  · exact ⟨u,2,go,by decide,dest.trans (if_neg done),rfl,rfl,rfl,rfl,
      by rw [modulus,if_neg done]; exact entry⟩

private theorem chooseMod {im : Image} (block : CodeAt im 0x1b48 code)
    (cur : Loaded r (j+1) (tab i) (dst i) s) (hi : i < 7) (hj : j < 8) :
    ∃ t n, Steps im s n n t ∧ n ≤ 7 ∧ t.pc = 0x1be8 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = modulus s i j := by
  have a : CodeAt im 0x1ba0 (part 22 3) := CodeAt.sub block 22 3 (by decide)
  have go := symRun_sound edge a s (cur.pc.trans (if_neg (by omega))) True.intro
  let v := edge.res.toState s
  have pc : v.pc = 0x1bd8 := by
    change (if (s.getReg .x21 != 0xffb360) then 0x1bd8#64 else 0x1bac) = _
    have ne : tab i ≠ 0xffb360 := by
      intro h
      have h' := tab_nat hi
      rw [h, show (0xffb360 : Word).toNat = 0xffb360 from rfl] at h'
      omega
    simp only [cur.table, bne_iff_ne]
    exact if_pos ne
  have load := loadMod block pc hi cur.table
  let u := (v.setReg .x12 (modAt v i)).setPC 0x1bdc
  have mask : u.getReg .x20 = word (2^j) := by
    have eq := cur.mask
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)] at eq
    exact eq
  obtain ⟨t,n,q,cap,tp,reg,mem,x,y,d⟩ := last block (s := u) (i := i) rfl hj mask rfl
  refine ⟨t,3+1+n,(go.trans load).trans q,by omega,tp,reg,mem,x,y,?_⟩
  exact d

private theorem mod_bounds (table : Table s) (hi : i < 7) (j : Nat) :
    0 < (modulus s i j).toNat ∧ (modulus s i j).toNat < 2^63 := by
  unfold modulus
  split
  · decide
  · refine ⟨table i hi,?_⟩
    simp only [modAt, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

private theorem dst_sub (hi : i < 7) : dst i + 0xffffffffffffffe8#64 = dst (i+1) := by
  have eq : dst i = dst (i+1) + word 24 := by
    rw [dst,dst,word,word,word, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [eq, BitVec.add_assoc, show word 24 + 0xffffffffffffffe8#64 = 0#64 from rfl, BitVec.add_zero]

private theorem dst_inc (hi : i < 7) :
    dst i + 0xfffffffffffffff0#64 = dst (i+1) + 8 := by
  rw [← dst_sub hi, BitVec.add_assoc]
  rfl

def record (s : MachineState) (r i j : Nat) :=
  encoded (s.getMem (ptr (sibling r (j+1)))) (s.getMem (ptr (sibling r (j+1))+8))
    (modulus s i j)

structure Written (i : Nat) (v : Word × Word) (s t : MachineState) : Prop where
  lo : t.getMem (dst (i+1)) = v.1
  hi : t.getMem (dst (i+1) + 8) = v.2
  frame : ∀ x, x ≠ dst (i+1) → x ≠ dst (i+1)+8 → t.getMem x = s.getMem x

private theorem put_words (hi : i < 7) (out : s.getReg .x22 = dst i) :
    put.res.obligs s ∧ (put.res.toState s).getReg .x22 = dst (i+1) ∧
    Written i (s.getReg .x10,s.getReg .x11) s (put.res.toState s) := by
  have size := dst_nat (i := i+1) hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Result.obligs, put.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, out, dst_sub hi,
      dst_inc hi, accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES,
      BitVec.toNat_add,size,show (8 : Word).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : 0x710e0 - 24*(i+1) + 8 < 2^64)]
    omega
  · change s.getReg .x22 + 0xffffffffffffffe8#64 = _
    rw [out,dst_sub hi]
  · simp only [Result.toState_getMem, put.res, memEval, Addr.eval, E.eval, out, dst_sub hi, dst_inc hi]
    rw [if_neg (by simp),if_true]
  · simp only [Result.toState_getMem, put.res, memEval, Addr.eval, E.eval, out, dst_sub hi, dst_inc hi]
    rw [if_true]
  · intro x a b
    apply Result.toState_getMem_frame
    simp only [put.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval,E.eval,out,dst_sub hi,dst_inc hi]
    · exact b
    · exact a

theorem Loaded.internal_of_code {im : Image} (prog : WalkCode im)
    (cur : Loaded r (j+1) (tab i) (dst i) s)
    (hi : i < 7) (hj : j < 8) (table : Table s) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 674 ∧ c ≤ 689 ∧
      Down r j (tab i) (dst (i+1)) t ∧ Written i (record s r i j) s t := by
  obtain ⟨u,n,q,cap,pc,reg,mem,x,y,d⟩ := chooseMod prog.walk cur hi hj
  obtain ⟨small,bound⟩ := mod_bounds table hi j
  obtain ⟨v,k,c,run,kc,cc,vp,vr,vm,words⟩ := divide_of_code prog pc (x.trans cur.lo) (y.trans cur.hi) d small bound
  have same := vr.trans reg
  simp only [regs, Prod.mk.injEq] at same
  obtain ⟨base,child,route,mask,addr,dest⟩ := same
  have shift := mask.trans cur.mask
  rw [pow_succ, Nat.mul_div_cancel _ (by decide)] at shift
  obtain ⟨valid,step,saved⟩ := put_words hi (dest.trans cur.dest)
  have code : CodeAt im 0x1c28 (part 56 3) := CodeAt.sub prog.walk 56 3 (by decide)
  have done := symRun_sound put code v vp valid
  rw [words] at saved
  refine ⟨_,n+k+3,n+c+3,(q.trans run).trans done,by omega,by omega,
    ⟨rfl,base.trans cur.base,child.trans cur.child,route.trans cur.route,shift,
      addr.trans cur.table,step⟩,saved.lo,saved.hi,?_⟩
  intro p h₁ h₂
  rw [saved.frame _ h₁ h₂, MachineState.getMem, vm, mem]
  rfl

theorem Loaded.internal (cur : Loaded r (j+1) (tab i) (dst i) s)
    (hi : i < 7) (hj : j < 8) (table : Table s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 674 ∧ c ≤ 689 ∧
      Down r j (tab i) (dst (i+1)) t ∧ Written i (record s r i j) s t :=
  Loaded.internal_of_code walkCode cur hi hj table

#print axioms Loaded.internal
end Alias29.U2752.Signer.Scan.HT3
