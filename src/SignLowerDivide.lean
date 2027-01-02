import SignLowerPick

/-! Reuse the HT3 arithmetic on the three relocated lower paths.
Only the call instruction itself needs a distinct displacement. -/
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
abbrev mode.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 0xffffffffffffffff#64))
  let e1 : E := (.bin .and e0 (.reg .x12))
  ⟨⟨{ RegFile.init with r23 := e1 }, [], []⟩, (.ite .eq e1 (.c 0#64) (.c 0x1018#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem mode : (symRun {} (HT3.part 40 3) 0x1000 3) = some mode.res := by rfl
abbrev strip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.bin .srl (.bin .sll (.reg .x11) (.c 8#64)) (.c 8#64)), r24 := (.bin .srl (.reg .x11) (.c 56#64)) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem strip : (symRun {} (HT3.part 43 3) 0x1000 3) = some strip.res := by rfl
abbrev check.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x23) (.c 0#64) (.c 0x1024#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem check : (symRun {} (HT3.part 47 1) 0x1000 1) = some check.res := by rfl
abbrev scale.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x10) (.c 131#64))
  let e1 : E := (.bin .add e0 (.reg .x24))
  let e2 : E := (.bin .sltu e1 (.reg .x24))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.c 131#64), r10 := e1, r11 := (.bin .add (.bin .add (.bin .mul (.reg .x11) (.c 131#64)) (.bin .mulhu (.reg .x10) (.c 131#64))) e2) }, [], []⟩, (.c 0x1020#64), .fuel, 8, 17⟩
theorem scale : (symRun {} (HT3.part 48 8) 0x1000 8) = some scale.res := by rfl
abbrev call2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1cf4#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call2 : (symRun {} [jump .ht2] 0x1cf0 1) = some call2.res := by rfl
abbrev call1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1e98#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call1 : (symRun {} [jump .ht1] 0x1e94 1) = some call1.res := by rfl
abbrev call0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1fe0#64) }, [], []⟩, (.c 0x151c#64), .jump, 1, 1⟩
theorem call0 : (symRun {} [jump .ht0] 0x1fdc 1) = some call0.res := by rfl

variable {l : Layer} {s t : MachineState} {x y w f : Word}

private theorem adjust (pc : s.pc = if f = 0 then atOp l 6 else atOp l 3)
    (flag : s.getReg .x23 = f) :
    ∃ t n, Steps image s n n t ∧ n ≤ 3 ∧ t.pc = atOp l 6 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = (if f = 0 then s.getReg .x11 else (s.getReg .x11 <<< (8 : Nat)) >>> (8 : Nat)) ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x23 = f ∧
      (f ≠ 0 → t.getReg .x24 = s.getReg .x11 >>> (56 : Nat)) := by
  by_cases fast : f = 0
  · rw [if_pos fast] at pc ⊢
    exact ⟨s,0,.refl _,by decide,pc,rfl,rfl,rfl,rfl,rfl,flag,fun h => (h fast).elim⟩
  · rw [if_neg fast] at pc ⊢
    have code : CodeAt image (atOp l 3) (HT3.part 43 3) :=
      shared l 3 3 (by decide) (by intro k; cases k <;> rfl)
    have run := symRun_reloc strip rfl code s pc True.intro
    refine ⟨_,3,run,by decide,?_,rfl,rfl,rfl,rfl,rfl,flag,fun _ => rfl⟩
    cases l <;> rfl

private theorem prepare (pc : s.pc = atOp l 0)
    (lo : s.getReg .x10 = x) (hi : s.getReg .x11 = y) (d : s.getReg .x12 = w) :
    ∃ t n, Steps image s n n t ∧ n ≤ 6 ∧ t.pc = atOp l 6 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = x ∧ t.getReg .x11 = upper y w ∧ t.getReg .x12 = w ∧
      t.getReg .x23 = test w ∧ (test w ≠ 0 → t.getReg .x24 = y >>> (56 : Nat)) := by
  have code : CodeAt image (atOp l 0) (HT3.part 40 3) :=
    shared l 0 3 (by decide) (by intro k; cases k <;> rfl)
  have go := symRun_reloc mode rfl code s pc True.intro
  let u := mode.res.st.toState s (mode.res.pc.eval s + (atOp l 0 - 0x1000))
  have flag : u.getReg .x23 = test w := by rw [← d]; rfl
  have dest : u.pc = if test w = 0 then atOp l 6 else atOp l 3 := by
    change (if (u.getReg .x23 == 0) then 0x1018#64 else 0x100c) + (atOp l 0 - 0x1000) = _
    simp only [flag,beq_iff_eq]
    split <;> cases l <;> rfl
  obtain ⟨t,n,tail,cap,here,reg,mem,a,b,e,h,q⟩ := adjust dest flag
  have same : u.getReg .x11 = y := hi
  rw [same] at b q
  exact ⟨t,3+n,go.trans tail,by omega,here,reg,mem,a.trans lo,b,e.trans d,h,q⟩

private theorem invoke (pc : s.pc = atOp l 6) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = atOp l 7 ∧ regs t = regs s ∧
      t.mem = s.mem ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x23 = s.getReg .x23 ∧ t.getReg .x24 = s.getReg .x24 := by
  have code : CodeAt image (atOp l 6) [jump l] := by
    have c := CodeAt.sub (body_at l) 6 1 (by cases l <;> decide)
    cases l <;> exact c
  cases l
  · exact ⟨_,symRun_sound call2 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound call1 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound call0 code s pc True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem rescale (pc : s.pc = atOp l 7)
    (lo : s.getReg .x10 = low (quotient x y w)) (hi : s.getReg .x11 = high (quotient x y w))
    (flag : s.getReg .x23 = test w) (saved : test w ≠ 0 → s.getReg .x24 = y >>> (56 : Nat)) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 9 ∧ c ≤ 18 ∧ t.pc = atOp l 16 ∧ regs t = regs s ∧
      t.mem = s.mem ∧ (t.getReg .x10,t.getReg .x11) = encoded x y w := by
  have a : CodeAt image (atOp l 7) (HT3.part 47 1) :=
    shared l 7 1 (by decide) (by intro k; cases k <;> rfl)
  have b : CodeAt image (atOp l 8) (HT3.part 48 8) :=
    shared l 8 8 (by decide) (by intro k; cases k <;> rfl)
  have go := symRun_reloc check rfl a s pc True.intro
  let u := check.res.st.toState s (check.res.pc.eval s + (atOp l 7 - 0x1000))
  have dest : u.pc = if test w = 0 then atOp l 16 else atOp l 8 := by
    change (if (s.getReg .x23 == 0) then 0x1024#64 else 0x1004) + (atOp l 7 - 0x1000) = _
    simp only [flag,beq_iff_eq]
    split <;> cases l <;> rfl
  unfold encoded
  dsimp only
  by_cases fast : test w = 0
  · rw [if_pos fast] at dest ⊢
    exact ⟨u,1,1,go,by decide,by decide,dest,rfl,rfl,Prod.ext lo hi⟩
  · have more := symRun_reloc scale rfl b u (dest.trans (if_neg fast)) True.intro
    refine ⟨_,9,18,go.trans more,by decide,by decide,?_,rfl,rfl,?_⟩
    · cases l <;> rfl
    · rw [if_neg fast,← lo,← hi,← saved fast]
      rfl

theorem divide (pc : s.pc = atOp l 0)
    (lo : s.getReg .x10 = x) (hi : s.getReg .x11 = y) (d : s.getReg .x12 = w)
    (pos : 0 < w.toNat) (small : w.toNat < 2^63) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 664 ∧ c ≤ 679 ∧ t.pc = atOp l 16 ∧
      regs t = regs s ∧ t.mem = s.mem ∧ (t.getReg .x10,t.getReg .x11) = encoded x y w := by
  obtain ⟨u,i,a,ic,up,ur,um,x0,y0,d0,flag,save⟩ := prepare pc lo hi d
  obtain ⟨v,call,here,link,vr,vm,x1,y1,d1,f1,g1⟩ := invoke up
  have dv : v.getReg .x12 = word w.toNat := by rw [word,BitVec.ofNat_toNat]; exact d1.trans d0
  obtain ⟨z,n,c,nc,cc,run,ret,q,r,_,keep,mem⟩ := divmod128_64_spec HT3.divide_at v here
    x (upper y w) w.toNat pos small (x1.trans x0) (y1.trans y0) dv
  have same : z.mem = v.mem := funext mem
  have zp : z.pc = atOp l 7 := ret.trans (by rw [link]; cases l <;> decide)
  obtain ⟨t,j,dur,b,jc,dc,tp,tr,tm,out⟩ := rescale (x := x) (y := y) (w := w) zp q r
    ((keep _ (by decide)).trans (f1.trans flag)) (fun h => (keep _ (by decide)).trans (g1.trans (save h)))
  exact ⟨_,i+1+n+j,i+1+c+dur,((a.trans call).trans run).trans b,by omega,by omega,tp,
    tr.trans ((HT3.div_regs keep).trans (vr.trans ur)),tm.trans (same.trans (vm.trans um)),out⟩

#print axioms divide

end

/-! Fetch the modulus by LHU. On HT1 the last internal edge
always uses one, including the shorter route. -/

section
variable {l : Layer} {s : MachineState} {i j r : Nat} {p : Pairs} {d : Word}

def tab (l : Layer) (i : Nat) := word (modBase l + 2*i)
def modAt (l : Layer) (s : MachineState) (i : Nat) := (s.getHalfword (tab l i)).zeroExtend 64
def Table (l : Layer) (s : MachineState) :=
  ∀ i, i < byLayer l 8 9 8 → 0 < (modAt l s i).toNat
def modulus (l : Layer) (s : MachineState) (i j : Nat) :=
  if l = .ht1 ∧ j = 0 then 1 else modAt l s i

theorem tab_nat (l : Layer) (hi : i < 9) : (tab l i).toNat = modBase l + 2*i := by
  have bound : modBase l ≤ 0xffb340 := by cases l <;> decide
  rw [tab,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem tab_next (l : Layer) (i : Nat) : tab l i + 2 = tab l (i+1) := by
  rw [tab,tab,word,word,Nat.mul_add,← Nat.add_assoc,BitVec.ofNat_add (modBase l+2*i) (2*1)]
  rfl

private theorem loadMod (pc : s.pc = descend l + 36) (hi : i < 9)
    (base : s.getReg .x21 = tab l i) :
    Steps image s 1 1 ((s.setReg .x12 (modAt l s i)).setPC (descend l + 40)) := by
  have code : CodeAt image (descend l + 36) [0x000ad603] := by
    have c := CodeAt.sub (select_at l) 9 1 (by cases l <;> decide)
    cases l <;> exact c
  have op : fetch image s = some (.base (.LHU .x12 .x21 0)) := (code.fetch s pc).trans rfl
  have valid : accessValid (tab l i) 2 = true := by
    simp only [accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,tab_nat l hi]
    cases l <;> simp only [modBase,byLayer] <;> omega
  refine .step op ?_ (.refl _)
  rw [classify_sound (m := .load .hu .x12 .x21 0#64) rfl,Micro.exec,base,BitVec.add_zero,
    LoadKind.width,if_pos valid,pc]
  cases l <;> rfl

abbrev testLast.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 1#64) }, [], []⟩, (.ite .ne (.reg .x20) (.c 1#64) (.c 0x1e7c#64) (.c 0x1e78#64)), .branch, 2, 2⟩
theorem testLast : (symRun {} (HT3.part 37 2) 0x1e70 2) = some testLast.res := by rfl
abbrev useOne.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 1#64) }, [], []⟩, (.c 0x1e7c#64), .fuel, 1, 1⟩
theorem useOne : (symRun {} (HT3.part 39 1) 0x1e78 1) = some useOne.res := by rfl

private theorem last (pc : s.pc = descend l + 40) (hj : j < 9)
    (mask : s.getReg .x20 = word (2^j)) (entry : s.getReg .x12 = modAt l s i) :
    ∃ t n, Steps image s n n t ∧ n ≤ 3 ∧ t.pc = atOp l 0 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = modulus l s i j := by
  cases l with
  | ht2 => exact ⟨s,0,.refl _,by decide,pc,rfl,rfl,rfl,rfl,entry⟩
  | ht0 => exact ⟨s,0,.refl _,by decide,pc,rfl,rfl,rfl,rfl,entry⟩
  | ht1 =>
    have a := CodeAt.sub (select_at .ht1) 10 2 (by decide)
    have b := CodeAt.sub (select_at .ht1) 12 1 (by decide)
    have go := symRun_sound testLast a s pc True.intro
    let u := testLast.res.toState s
    have dest : u.pc = if j = 0 then 0x1e78 else 0x1e7c := by
      change (if (s.getReg .x20 != 1) then 0x1e7c#64 else 0x1e78) = _
      rw [mask]
      interval_cases j <;> rfl
    by_cases done : j = 0
    · have run := symRun_sound useOne b u (dest.trans (if_pos done)) True.intro
      exact ⟨_,3,go.trans run,by decide,rfl,rfl,rfl,rfl,rfl,by rw [modulus,if_pos ⟨rfl,done⟩]; rfl⟩
    · exact ⟨u,2,go,by decide,dest.trans (if_neg done),rfl,rfl,rfl,rfl,
        by rw [modulus,if_neg (fun h => done h.2)]; exact entry⟩

theorem Loaded.chooseMod (cur : Loaded l r (j+1) p (tab l i) d s)
    (hi : i < 9) (hj : j < 9) :
    ∃ t n, Steps image s n n t ∧ n ≤ 4 ∧ t.pc = atOp l 0 ∧ regs t = regs s ∧ t.mem = s.mem ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
      t.getReg .x12 = modulus l s i j := by
  have load := loadMod (cur.pc.trans (if_neg (Nat.succ_ne_zero j))) hi cur.table
  let u := (s.setReg .x12 (modAt l s i)).setPC (descend l + 40)
  have mask : u.getReg .x20 = word (2^j) := by
    have eq := cur.mask
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)] at eq
    exact eq
  obtain ⟨t,n,q,cap,tp,reg,mem,x,y,d⟩ := last (l := l) (s := u) (i := i) rfl hj mask rfl
  exact ⟨t,1+n,load.trans q,by omega,tp,reg,mem,x,y,d⟩

theorem mod_bounds (table : Table l s) (hi : i < byLayer l 8 9 8) (j : Nat) :
    0 < (modulus l s i j).toNat ∧ (modulus l s i j).toNat < 2^63 := by
  unfold modulus
  split
  · decide
  · refine ⟨table i hi,?_⟩
    simp only [modAt,BitVec.zeroExtend,BitVec.toNat_setWidth]; omega

#print axioms Loaded.chooseMod

end

end Alias29.U2752.Signer.Scan.Lower
