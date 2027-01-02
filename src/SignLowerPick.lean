import SignHT3Divide

/-! The three lower signer paths share the division and pointer walk.
Check the layer-specific setup, branch offsets and field addresses
against the image while reusing the common instruction words. -/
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
inductive Layer where
  | ht2 | ht1 | ht0
  deriving DecidableEq

def byLayer {α : Type} (l : Layer) (two one zero : α) : α :=
  match l with
  | .ht2 => two
  | .ht1 => one
  | .ht0 => zero

def entry (l : Layer) : Word := byLayer l 0x1c9c 0x1e24 0x1f88
def descend (l : Layer) : Word := byLayer l 0x1cb0 0x1e48 0x1f9c
def work (l : Layer) : Word := byLayer l 0x1cd8 0x1e7c 0x1fc4
def atOp (l : Layer) (i : Nat) := work l + word (4*i)
def exitPC (l : Layer) : Word := byLayer l 0x1d68 0x1f0c 0x2054
def rowSlot (l : Layer) : Word := byLayer l 4344 4336 4328
def limit (l : Layer) : Nat := byLayer l 512 992 512
def depth (l : Layer) (r : Nat) := byLayer l 8 (if r < 960 then 9 else 8) 8
def route (l : Layer) (r : Nat) := byLayer l r (if r < 960 then r else r-480) r
def modBase (l : Layer) : Nat := byLayer l 0xffb340 0xffb320 0xffb300
def divisor (l : Layer) : Nat := byLayer l 55713 55563 54398
def carrySlot (l : Layer) : Word := byLayer l 0x70d50 0x70d38 0x70d20
def nonceSlot (l : Layer) : Word := byLayer l 0x70cc0 0x70ca8 0x70c90

def setup (l : Layer) : List (BitVec 32) :=
  byLayer l [0x82813983,0x10000a13,0x00ffbab7,0x340a8a93,0x03813b03]
    [0x82013983,0x20000a13,0x3c000393,0x0079e663,0xe2098993,0x001a5a13,
      0x00ffbab7,0x320a8a93,0x03813b03]
    [0x81813983,0x10000a13,0x00ffbab7,0x300a8a93,0x03813b03]

def select (l : Layer) : List (BitVec 32) :=
  HT3.part 13 8 ++ [byLayer l 0x060a0263 0x060a0863 0x060a0263,0x000ad603] ++
    byLayer l [] (HT3.part 37 3) []

def jump (l : Layer) : BitVec 32 := byLayer l 0x82dff0ef 0xe88ff0ef 0xd40ff0ef
def back (l : Layer) : BitVec 32 := byLayer l 0xf81ff06f 0xf75ff06f 0xf81ff06f
def carry (l : Layer) : List (BitVec 32) :=
  [byLayer l 0x0000e637 0x0000e637 0x0000d637,byLayer l 0x9a160613 0x90b60613 0x47e60613,
   byLayer l 0xfe0ff0ef 0xe3cff0ef 0xcf4ff0ef,0x000713b7,
   byLayer l 0xd5038393 0xd3838393 0xd2038393,0x00a3b023,0x00b3b423,0x02c13023,0x0108e383,
   0x00071437,byLayer l 0xcc040413 0xca840413 0xc9040413,0x00743023,0x03613c23]

def body (l : Layer) : List (BitVec 32) :=
  HT3.part 40 6 ++ [jump l] ++ HT3.part 47 15 ++ [back l] ++ carry l

theorem setup_at (l : Layer) : CodeAt image (entry l) (setup l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem select_at (l : Layer) : CodeAt image (descend l) (select l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem body_at (l : Layer) : CodeAt image (work l) (body l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem shared (l : Layer) (i n : Nat) {code : List (BitVec 32)}
    (bound : i+n ≤ 36) (eq : ∀ k, ((body k).drop i).take n = code) :
    CodeAt image (atOp l i) code := by
  rw [← eq l]
  exact CodeAt.sub (body_at l) i n (by rw [show (body l).length = 36 by cases l <;> rfl]; exact bound)

theorem carry_at (l : Layer) : CodeAt image (atOp l 23) (carry l) := by
  have eq : ((body l).drop 23).take 13 = carry l := by cases l <;> rfl
  rw [← eq]
  exact CodeAt.sub (body_at l) 23 13 (by cases l <;> decide)

#print axioms body_at

end

/-! The pointers come from each successful tree call. The selected
child stores the next pair, and its sibling provides the two input
limbs. This file covers all three lower paths, including short HT1. -/

section
variable {l : Layer} {s t : MachineState} {r i j : Nat} {m d : Word}

def Cell (x : Word) := 0x80000 ≤ x.toNat ∧ x.toNat + 24 ≤ 2^24 ∧ x.toNat % 8 = 0
def children (s : MachineState) (x : Word) : Word × Word :=
  let v := s.getMem (x+16)
  ((extractWord32 v 0).zeroExtend 64,(extractWord32 v 1).zeroExtend 64)

abbrev Pairs := Nat → Word × Word
variable {p : Pairs}

def bit (l : Layer) (r j : Nat) := word (route l r) &&& word (2^j)
def chosen (l : Layer) (r j : Nat) (p : Pairs) :=
  if bit l r j = 0 then (p j).1 else (p j).2
def sibling (l : Layer) (r j : Nat) (p : Pairs) :=
  if bit l r j = 0 then (p j).2 else (p j).1

structure Trail (l : Layer) (r : Nat) (p : Pairs) (s : MachineState) : Prop where
  child : ∀ j, j ≤ depth l r → Cell (chosen l r j p)
  other : ∀ j, j ≤ depth l r → Cell (sibling l r j p)
  next : ∀ j, j < depth l r → children s (chosen l r (j+1) p) = p j

structure Cursor (l : Layer) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = descend l
  base : s.getReg .x2 = 0x18d0
  left : s.getReg .x17 = (p j).1
  right : s.getReg .x18 = (p j).2
  key : s.getReg .x19 = word (route l r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

abbrev init2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff828#64))), r20 := (.c 0x100#64), r21 := (.c 0xffb340#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff828#64⟩ 8]⟩, (.c 0x1cb0#64), .fuel, 5, 5⟩
theorem init2 : (symRun {} (setup .ht2) 0x1c9c 5) = some init2.res := by rfl
abbrev init0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff818#64))), r20 := (.c 0x100#64), r21 := (.c 0xffb300#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff818#64⟩ 8]⟩, (.c 0x1f9c#64), .fuel, 5, 5⟩
theorem init0 : (symRun {} (setup .ht0) 0x1f88 5) = some init0.res := by rfl
abbrev test1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff820#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := (.c 0x3c0#64), r19 := e1, r20 := (.c 0x200#64) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff820#64⟩ 8]⟩, (.ite .ltu e1 (.c 0x3c0#64) (.c 0x1e3c#64) (.c 0x1e34#64)), .branch, 4, 4⟩
theorem test1 : (symRun {} ((setup .ht1).take 4) 0x1e24 4) = some test1.res := by rfl
abbrev short1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .add (.reg .x19) (.c 0xfffffffffffffe20#64)), r20 := (.bin .srl (.reg .x20) (.c 1#64)) }, [], []⟩, (.c 0x1e3c#64), .fuel, 2, 2⟩
theorem short1 : (symRun {} (((setup .ht1).drop 4).take 2) 0x1e34 2) = some short1.res := by rfl
abbrev init1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.c 0xffb320#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8]⟩, (.c 0x1e48#64), .fuel, 3, 3⟩
theorem init1 : (symRun {} ((setup .ht1).drop 6) 0x1e3c 3) = some init1.res := by rfl

private theorem short_key (h : ¬r < 960) :
    word r + 0xfffffffffffffe20#64 = word (route .ht1 r) := by
  have e : word r = word (r-480) + word 480 := by
    rw [word, word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  rw [e,BitVec.add_assoc,show word 480 + 0xfffffffffffffe20#64 = 0#64 from rfl,
    BitVec.add_zero,route,if_neg h]; rfl

private theorem start_one (pc : s.pc = entry .ht1) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 992) (row : s.getMem 4336 = word r) (path : s.getMem 0x1908 = d)
    (left : s.getReg .x17 = (p (depth .ht1 r)).1) (right : s.getReg .x18 = (p (depth .ht1 r)).2) :
    ∃ t n, Steps image s n n t ∧ n ≤ 9 ∧ Cursor .ht1 r (depth .ht1 r) p 0xffb320 d t ∧ t.mem = s.mem := by
  have a := CodeAt.sub (setup_at .ht1) 0 4 (by decide)
  have b := CodeAt.sub (setup_at .ht1) 4 2 (by decide)
  have c := CodeAt.sub (setup_at .ht1) 6 3 (by decide)
  have go := symRun_sound test1 a s pc (by
    simp only [Result.obligs,test1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
  let u := test1.res.toState s
  have ux : u.getReg .x19 = word r := by
    change s.getMem (s.getReg .x2 + 0xfffffffffffff820#64) = _
    rw [base]; exact row
  have up : u.pc = if r < 960 then 0x1e3c else 0x1e34 := by
    change (if (u.getReg .x19).ult 960 then 0x1e3c else 0x1e34) = _
    simp only [ux,word,BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2^64),show (960 : Word).toNat = 960 from rfl]
  have mid : ∃ v n, Steps image s n n v ∧ n ≤ 6 ∧ v.pc = 0x1e3c ∧
      v.getReg .x2 = 0x18d0 ∧ v.getReg .x17 = s.getReg .x17 ∧ v.getReg .x18 = s.getReg .x18 ∧
      v.getReg .x19 = word (route .ht1 r) ∧ v.getReg .x20 = word (2^depth .ht1 r) ∧ v.mem = s.mem := by
    by_cases long : r < 960
    · exact ⟨u,4,go,by decide,up.trans (if_pos long),base,rfl,rfl,
        by rw [ux,route,if_pos long]; rfl,by rw [depth,if_pos long]; rfl,rfl⟩
    · have cut := symRun_sound short1 b u (up.trans (if_neg long)) True.intro
      refine ⟨_,6,go.trans cut,by decide,rfl,base,rfl,rfl,?_,?_,rfl⟩
      · change u.getReg .x19 + 0xfffffffffffffe20#64 = _
        rw [ux,short_key long]
      · change u.getReg .x20 >>> (1 : Nat) = _
        rw [show u.getReg .x20 = 512 from rfl,depth,if_neg long]
        rfl
  obtain ⟨v,n,q,cap,here,vb,x,y,key,mask,mem⟩ := mid
  have done := symRun_sound init1 c v here (by
    simp only [Result.obligs,init1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vb]; decide)
  refine ⟨_,n+3,q.trans done,by omega,⟨rfl,vb,x.trans left,y.trans right,key,mask,rfl,?_⟩,mem⟩
  change v.getMem (v.getReg .x2 + 56) = _
  rw [vb, MachineState.getMem, mem]
  exact path

theorem start (pc : s.pc = entry l) (base : s.getReg .x2 = 0x18d0)
    (hr : r < limit l) (row : s.getMem (rowSlot l) = word r) (path : s.getMem 0x1908 = d)
    (left : s.getReg .x17 = (p (depth l r)).1) (right : s.getReg .x18 = (p (depth l r)).2) :
    ∃ t n, Steps image s n n t ∧ n ≤ 9 ∧
      Cursor l r (depth l r) p (word (modBase l)) d t ∧ t.mem = s.mem := by
  cases l
  · have go := symRun_sound init2 (setup_at .ht2) s pc (by
      simp only [Result.obligs,init2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    refine ⟨_,5,go,by decide,⟨rfl,base,left,right,?_,rfl,rfl,?_⟩,rfl⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff828#64) = _
      rw [base]; exact row
    · change s.getMem (s.getReg .x2 + 56) = _
      rw [base]; exact path
  · exact start_one pc base hr row path left right
  · have go := symRun_sound init0 (setup_at .ht0) s pc (by
      simp only [Result.obligs,init0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    refine ⟨_,5,go,by decide,⟨rfl,base,left,right,?_,rfl,rfl,?_⟩,rfl⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff818#64) = _
      rw [base]; exact row
    · change s.getMem (s.getReg .x2 + 56) = _
      rw [base]; exact path

#print axioms start

end

/-! Select the next lower edge, read both sibling limbs, halve
the mask and branch either to the table read or to the carry. -/

section
variable {l : Layer} {s : MachineState} {r j : Nat} {p : Pairs} {m d : Word}

abbrev choose.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x19) (.reg .x20))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x1014#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem choose : (symRun {} (HT3.part 13 2) 0x1000 2) = some choose.res := by rfl
abbrev swap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.reg .x17), r17 := (.reg .x18), r18 := (.reg .x17) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem swap : (symRun {} (HT3.part 15 3) 0x1000 3) = some swap.res := by rfl
abbrev read.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.ld (.reg .x18)), r11 := (.ld (.bin .add (.reg .x18) (.c 8#64))), r20 := (.bin .srl (.reg .x20) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x18)), 8#64⟩ 8, .valid ⟨(some (.reg .x18)), 0#64⟩ 8]⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem read : (symRun {} (HT3.part 18 3) 0x1000 3) = some read.res := by rfl

theorem depth_bound (l : Layer) (r : Nat) : 8 ≤ depth l r ∧ depth l r ≤ 9 := by
  unfold depth
  cases l <;> split <;> decide

structure Chosen (l : Layer) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = descend l + 20
  base : s.getReg .x2 = 0x18d0
  child : s.getReg .x17 = chosen l r j p
  other : s.getReg .x18 = sibling l r j p
  key : s.getReg .x19 = word (route l r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

theorem Cursor.pick (cur : Cursor l r j p m d s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 5 ∧ Chosen l r j p m d t ∧ t.mem = s.mem := by
  have a : CodeAt image (descend l) (HT3.part 13 2) := by
    have h := CodeAt.sub (select_at l) 0 2 (by cases l <;> decide)
    cases l <;> exact h
  have b : CodeAt image (descend l + 8) (HT3.part 15 3) := by
    have h := CodeAt.sub (select_at l) 2 3 (by cases l <;> decide)
    cases l <;> exact h
  have go := symRun_reloc choose rfl a s cur.pc True.intro
  let v := choose.res.st.toState s (choose.res.pc.eval s + (descend l - 0x1000))
  have dest : v.pc = if bit l r j = 0 then descend l + 20 else descend l + 8 := by
    change (if ((s.getReg .x19 &&& s.getReg .x20) == 0) then 0x1014#64 else 0x1008) +
      (descend l - 0x1000) = _
    simp only [cur.key,cur.mask,bit,beq_iff_eq]
    split
    · rename_i h
      refine Eq.trans ?_ (if_pos h).symm
      cases l <;> rfl
    · rename_i h
      refine Eq.trans ?_ (if_neg h).symm
      cases l <;> rfl
  by_cases keep : bit l r j = 0
  · refine ⟨v,2,go,by decide,⟨dest.trans (if_pos keep),cur.base,?_,?_,
      cur.key,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · rw [chosen,if_pos keep]; exact cur.left
    · rw [sibling,if_pos keep]; exact cur.right
  · have step := symRun_reloc swap rfl b v (dest.trans (if_neg keep)) True.intro
    refine ⟨_,5,go.trans step,by decide,⟨?_,cur.base,?_,?_,cur.key,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · cases l <;> rfl
    · rw [chosen,if_neg keep]; exact cur.right
    · rw [sibling,if_neg keep]; exact cur.left

structure Loaded (l : Layer) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = if j = 0 then atOp l 23 else descend l + 36
  base : s.getReg .x2 = 0x18d0
  lo : s.getReg .x10 = s.getMem (sibling l r j p)
  hi : s.getReg .x11 = s.getMem (sibling l r j p + 8)
  child : s.getReg .x17 = chosen l r j p
  key : s.getReg .x19 = word (route l r)
  mask : s.getReg .x20 = word (2^j/2)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

private theorem jump_carry (pc : s.pc = descend l + 32) :
    Steps image s 1 1 (s.setPC (if s.getReg .x20 = 0 then atOp l 23 else descend l + 36)) := by
  have code : CodeAt image (descend l + 32) [byLayer l 0x060a0263 0x060a0863 0x060a0263] := by
    have h := CodeAt.sub (select_at l) 8 1 (by cases l <;> decide)
    cases l <;> exact h
  have op : fetch image s = some (.base (.BEQ .x20 .x0 (byLayer l 100 112 100))) := by
    refine (code.fetch s pc).trans ?_
    cases l <;> rfl
  refine .step op ?_ (.refl _)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,
    show s.getReg .x0 = 0 by rfl,beq_iff_eq]
  split_ifs <;> cases l <;> rfl

theorem Cursor.load (cur : Cursor l r j p m d s) (hj : j ≤ depth l r)
    (valid : Cell (sibling l r j p)) :
    ∃ t n, Steps image s n n t ∧ n ≤ 9 ∧ Loaded l r j p m d t ∧ t.mem = s.mem := by
  obtain ⟨v,n,go,cap,hit,mem⟩ := cur.pick
  have code : CodeAt image (descend l + 20) (HT3.part 18 3) := by
    have h := CodeAt.sub (select_at l) 5 3 (by cases l <;> decide)
    cases l <;> exact h
  have run := symRun_reloc read rfl code v hit.pc (by
    unfold Cell at valid
    simp only [Result.obligs,read.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hit.other,BitVec.add_zero,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let w := read.res.st.toState v (read.res.pc.eval v + (descend l + 20 - 0x1000))
  have wp : w.pc = descend l + 32 := by cases l <;> rfl
  have step := jump_carry wp
  have bound : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) (by have := depth_bound l r; omega)
  have mask : w.getReg .x20 = word (2^j/2) := by
    change v.getReg .x20 >>> (1 : Nat) = _
    rw [hit.mask,word,word]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,n+3+1,(go.trans run).trans step,by omega,⟨?_,hit.base,?_,?_,hit.child,
    hit.key,mask,hit.table,hit.dest⟩,mem⟩
  · change (if w.getReg .x20 = 0 then atOp l 23 else descend l + 36) = _
    have zero : word (2^j/2) = 0 ↔ j = 0 := by
      rw [← BitVec.toNat_inj,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      cases j with
      | zero => decide
      | succ j =>
        rw [pow_succ,Nat.mul_div_cancel _ (by decide),show (0 : Word).toNat = 0 from rfl]
        simp
    simp only [mask,zero]
  · change v.getMem (v.getReg .x18) = v.getMem _
    rw [hit.other]
  · change v.getMem (v.getReg .x18+8) = v.getMem _
    rw [hit.other]

#print axioms Cursor.load

end

end Alias29.U2752.Signer.Scan.Lower
