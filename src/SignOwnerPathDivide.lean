import SignOwnerPathCode

/-! The owner rows contain only powers of two. Both branches around
the shared divider therefore skip the high-byte conversion. -/

namespace Alias29.U2752.Signer.Scan.OwnerPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (divmod128_64_spec)
open HT3 (word value low high regs test)
open Lower (Pairs mode check)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def tab (l : Height) (i : Nat) := word (modBase l + 2*i)
def modulus (l : Height) (i : Nat) : Nat :=
  if i = 0 then 128 else if i ≤ 2 then 512 else if i = top l then 256 else 16

def Table (l : Height) (s : MachineState) : Prop :=
  ∀ i, i ≤ top l → (s.getHalfword (tab l i)).zeroExtend 64 = word (modulus l i)

theorem mod_bounds (l : Height) (i : Nat) :
    0 < modulus l i ∧ modulus l i < 2^63 ∧ test (word (modulus l i)) = 0 := by
  unfold modulus
  split_ifs <;> decide

variable {l : Height} {s : MachineState} {i j r : Nat} {p : Pairs} {d x y : Word}

theorem tab_nat (l : Height) (hi : i ≤ top l) : (tab l i).toNat = modBase l + 2*i := by
  have := bound l
  rw [tab,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold modBase height; omega)]

theorem tab_next (l : Height) (i : Nat) : tab l i + 2 = tab l (i+1) := by
  rw [tab,tab,word,word,Nat.mul_add,← Nat.add_assoc,BitVec.ofNat_add (modBase l+2*i) (2*1)]
  rfl

private theorem loadMod (pc : s.pc = descend l + 32) (hi : i ≤ top l)
    (base : s.getReg .x21 = tab l i) (table : Table l s) :
    Steps image s 1 1 ((s.setReg .x12 (word (modulus l i))).setPC (atOp l 0)) := by
  have code : CodeAt image (descend l + 32) [0x000ad603] := CodeAt.sub (select_at l) 8 1 (by decide)
  have op : fetch image s = some (.base (.LHU .x12 .x21 0)) := (code.fetch s pc).trans rfl
  have valid : accessValid (tab l i) 2 = true := by
    have := bound l
    simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,tab_nat l hi,
      modBase,height]
    omega
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .load .hu .x12 .x21 0#64) rfl,Micro.exec,base,BitVec.add_zero,
    LoadKind.width,if_pos valid,pc,← table i hi]
  cases l <;> rfl

abbrev call4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x71f8#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call4 : (symRun {} [jump .h4] 0x71f4 1) = some call4.res := by rfl
abbrev call5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x72b0#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call5 : (symRun {} [jump .h5] 0x72ac 1) = some call5.res := by rfl
abbrev call6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x7368#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call6 : (symRun {} [jump .h6] 0x7364 1) = some call6.res := by rfl

private theorem invoke (pc : s.pc = atOp l 6) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = atOp l 7 ∧ regs t = regs s ∧
      t.mem = s.mem ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x18 = s.getReg .x18 := by
  have code : CodeAt image (atOp l 6) [jump l] := by
    have c := CodeAt.sub (body_at l) 6 1 (by cases l <;> decide)
    cases l <;> exact c
  cases l
  · exact ⟨_,symRun_sound call4 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound call5 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound call6 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def record (l : Height) (r i j : Nat) (p : Pairs) (s : MachineState) :=
  let label := value (s.getMem (sibling r j p)) (s.getMem (sibling r j p+8))
  (low (label / modulus l i),high (label / modulus l i))

theorem Loaded.divide (cur : Loaded l r j p (tab l i) d s) (hi : i ≤ top l) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 654 ∧ c ≤ 660 ∧ t.pc = atOp l 16 ∧
      regs t = regs s ∧ t.getReg .x18 = s.getReg .x18 ∧ t.mem = s.mem ∧
      (t.getReg .x10,t.getReg .x11) = record l r i j p s := by
  have read := loadMod cur.pc hi cur.table table
  let a := (s.setReg .x12 (word (modulus l i))).setPC (atOp l 0)
  obtain ⟨pos,small,fast⟩ := mod_bounds l i
  have code : CodeAt image (atOp l 0) (HT3.part 40 3) :=
    shared l 0 3 (by intro k; cases k <;> rfl) (by decide)
  have go := symRun_reloc mode rfl code a rfl True.intro
  let u := mode.res.st.toState a (mode.res.pc.eval a + (atOp l 0 - 0x1000))
  have flag : u.getReg .x23 = 0 := fast
  have dest : u.pc = atOp l 6 := by
    change (if (u.getReg .x23 == 0) then 0x1018#64 else 0x100c) + (atOp l 0 - 0x1000) = _
    rw [flag]
    cases l <;> rfl
  obtain ⟨v,call,here,link,vr,vm,x,y,z,f,other⟩ := invoke dest
  obtain ⟨w,n,c,nc,cc,run,ret,q,rh,_,keep,mem⟩ := divmod128_64_spec HT3.divide_at v here
    _ _ (modulus l i) pos small (x.trans cur.lo) (y.trans cur.hi) z
  have wp : w.pc = atOp l 7 := ret.trans (by rw [link]; cases l <;> decide)
  have branch : CodeAt image (atOp l 7) (HT3.part 47 1) :=
    shared l 7 1 (by intro k; cases k <;> rfl) (by decide)
  have done := symRun_reloc check rfl branch w wp True.intro
  refine ⟨_,1+3+1+n+1,1+3+1+c+1,(((read.trans go).trans call).trans run).trans done,
    by omega,by omega,?_,(HT3.div_regs keep).trans vr,(keep _ (by decide)).trans other,
    (funext mem).trans vm,Prod.ext q rh⟩
  change (if (w.getReg .x23 == 0) then 0x1024#64 else 0x1004) + (atOp l 7 - 0x1000) = _
  rw [keep _ (by decide),f,flag]
  cases l <;> rfl

#print axioms Loaded.divide

end Alias29.U2752.Signer.Scan.OwnerPath
