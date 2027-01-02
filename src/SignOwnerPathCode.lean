import SignLowerPath

/-! The three owner-tree return sites. A selected pair enters the
path routine for its height. Every sibling contributes a quotient,
including the last sibling. -/

namespace Alias29.U2752.Signer.Scan.OwnerPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (word)
open Lower (Cell children Pairs)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

inductive Height where
  | h4 | h5 | h6
  deriving DecidableEq

def byHeight {α : Type} (l : Height) (four five six : α) : α :=
  match l with
  | .h4 => four
  | .h5 => five
  | .h6 => six

def top (l : Height) : Nat := byHeight l 3 4 5
def height (l : Height) := top l + 1
def resume (l : Height) : Word := byHeight l 0x7190 0x7248 0x7300
def entry (l : Height) : Word := byHeight l 0x71a4 0x725c 0x7314
def descend (l : Height) : Word := byHeight l 0x71b8 0x7270 0x7328
def atOp (l : Height) (i : Nat) := descend l + word (36+4*i)
def modBase (l : Height) := 0xffb300 + 32 * height l

theorem bound (l : Height) : 3 ≤ top l ∧ top l ≤ 5 := by cases l <;> decide

def setup (l : Height) : List (BitVec 32) :=
  [0x84013983,byHeight l 0x00800a13 0x01000a13 0x02000a13,0x00ffbab7,
    byHeight l 0x380a8a93 0x3a0a8a93 0x3c0a8a93,0x03813b03]

def jump (l : Height) : BitVec 32 := byHeight l 0xb28fa0ef 0xa70fa0ef 0x9b8fa0ef
def endJump (l : Height) : BitVec 32 := byHeight l 0x1740006f 0x0bc0006f 0x0040006f
def select := HT3.part 13 8 ++ [0x000ad603]
def body (l : Height) : List (BitVec 32) :=
  HT3.part 40 6 ++ [jump l] ++ HT3.part 47 12 ++ [0x000a0a63] ++
  HT3.part 59 3 ++ [0xf81ff06f,0x03613c23,endJump l]

theorem setup_at (l : Height) : CodeAt image (entry l) (setup l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem select_at (l : Height) : CodeAt image (descend l) select := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem body_at (l : Height) : CodeAt image (atOp l 0) (body l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem shared (l : Height) (i n : Nat) {code : List (BitVec 32)}
    (eq : ∀ k, ((body k).drop i).take n = code) (size : i+n ≤ 26) :
    CodeAt image (atOp l i) code := by
  rw [← eq l]
  have pc : atOp l i = atOp l 0 + word (4*i) := by
    simp only [atOp,word,Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  rw [pc]
  exact CodeAt.sub (body_at l) i n (by rw [show (body l).length = 26 by cases l <;> rfl]; exact size)

section
variable {l : Height} {s : MachineState} {r j : Nat} {p : Pairs} {m d : Word}

def bit (r j : Nat) := word r &&& word (2^j)
def chosen (r j : Nat) (p : Pairs) :=
  if bit r j = 0 then (p j).1 else (p j).2
def sibling (r j : Nat) (p : Pairs) :=
  if bit r j = 0 then (p j).2 else (p j).1

structure Trail (l : Height) (r : Nat) (p : Pairs) (s : MachineState) : Prop where
  child : ∀ j, j ≤ top l → Cell (chosen r j p)
  other : ∀ j, j ≤ top l → Cell (sibling r j p)
  next : ∀ j, j < top l → children s (chosen r (j+1) p) = p j

structure Cursor (l : Height) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = descend l
  base : s.getReg .x2 = 0x18d0
  left : s.getReg .x17 = (p j).1
  right : s.getReg .x18 = (p j).2
  key : s.getReg .x19 = word r
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

abbrev init4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff840#64))), r20 := (.c 8#64), r21 := (.c 0xffb380#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff840#64⟩ 8]⟩, (.c 0x71b8#64), .fuel, 5, 5⟩
theorem init4 : (symRun {} (setup .h4) 0x71a4 5) = some init4.res := by rfl
abbrev init5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff840#64))), r20 := (.c 16#64), r21 := (.c 0xffb3a0#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff840#64⟩ 8]⟩, (.c 0x7270#64), .fuel, 5, 5⟩
theorem init5 : (symRun {} (setup .h5) 0x725c 5) = some init5.res := by rfl
abbrev init6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff840#64))), r20 := (.c 32#64), r21 := (.c 0xffb3c0#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffff840#64⟩ 8]⟩, (.c 0x7328#64), .fuel, 5, 5⟩
theorem init6 : (symRun {} (setup .h6) 0x7314 5) = some init6.res := by rfl

theorem start (pc : s.pc = entry l) (base : s.getReg .x2 = 0x18d0)
    (row : s.getMem 4368 = word r) (path : s.getMem 0x1908 = d)
    (left : s.getReg .x17 = (p (top l)).1) (right : s.getReg .x18 = (p (top l)).2) :
    ∃ t, Steps image s 5 5 t ∧ Cursor l r (top l) p (word (modBase l)) d t ∧ t.mem = s.mem := by
  have key : s.getMem (s.getReg .x2 + 0xfffffffffffff840#64) = word r := by rw [base]; exact row
  have dst : s.getMem (s.getReg .x2 + 56) = d := by rw [base]; exact path
  cases l
  · have go := symRun_sound init4 (setup_at .h4) s pc (by
      simp only [Result.obligs,init4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    exact ⟨_,go,⟨rfl,base,left,right,key,rfl,rfl,dst⟩,rfl⟩
  · have go := symRun_sound init5 (setup_at .h5) s pc (by
      simp only [Result.obligs,init5.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    exact ⟨_,go,⟨rfl,base,left,right,key,rfl,rfl,dst⟩,rfl⟩
  · have go := symRun_sound init6 (setup_at .h6) s pc (by
      simp only [Result.obligs,init6.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    exact ⟨_,go,⟨rfl,base,left,right,key,rfl,rfl,dst⟩,rfl⟩

open Lower (choose swap read)

structure Chosen (l : Height) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = descend l + 20
  base : s.getReg .x2 = 0x18d0
  child : s.getReg .x17 = chosen r j p
  other : s.getReg .x18 = sibling r j p
  key : s.getReg .x19 = word r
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
    exact h
  have go := symRun_reloc choose rfl a s cur.pc True.intro
  let v := choose.res.st.toState s (choose.res.pc.eval s + (descend l - 0x1000))
  have dest : v.pc = if bit r j = 0 then descend l + 20 else descend l + 8 := by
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
  by_cases keep : bit r j = 0
  · refine ⟨v,2,go,by decide,⟨dest.trans (if_pos keep),cur.base,?_,?_,
      cur.key,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · rw [chosen,if_pos keep]; exact cur.left
    · rw [sibling,if_pos keep]; exact cur.right
  · have step := symRun_reloc swap rfl b v (dest.trans (if_neg keep)) True.intro
    refine ⟨_,5,go.trans step,by decide,⟨?_,cur.base,?_,?_,cur.key,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · cases l <;> rfl
    · rw [chosen,if_neg keep]; exact cur.right
    · rw [sibling,if_neg keep]; exact cur.left

structure Loaded (l : Height) (r j : Nat) (p : Pairs) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = descend l + 32
  base : s.getReg .x2 = 0x18d0
  lo : s.getReg .x10 = s.getMem (sibling r j p)
  hi : s.getReg .x11 = s.getMem (sibling r j p + 8)
  child : s.getReg .x17 = chosen r j p
  other : s.getReg .x18 = sibling r j p
  key : s.getReg .x19 = word r
  mask : s.getReg .x20 = word (2^j/2)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

theorem Cursor.load (cur : Cursor l r j p m d s) (hj : j ≤ top l)
    (valid : Cell (sibling r j p)) :
    ∃ t n, Steps image s n n t ∧ n ≤ 8 ∧ Loaded l r j p m d t ∧ t.mem = s.mem := by
  obtain ⟨v,n,go,cap,hit,mem⟩ := cur.pick
  have code : CodeAt image (descend l + 20) (HT3.part 18 3) := by
    have h := CodeAt.sub (select_at l) 5 3 (by cases l <;> decide)
    exact h
  have run := symRun_reloc read rfl code v hit.pc (by
    unfold Cell at valid
    simp only [Result.obligs,read.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hit.other,BitVec.add_zero,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,MEMORY_BYTES,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let w := read.res.st.toState v (read.res.pc.eval v + (descend l + 20 - 0x1000))
  have wp : w.pc = descend l + 32 := by cases l <;> rfl
  have bound : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) (by have := bound l; omega)
  have mask : w.getReg .x20 = word (2^j/2) := by
    change v.getReg .x20 >>> (1 : Nat) = _
    rw [hit.mask,word,word]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega)]

  refine ⟨_,n+3,go.trans run,by omega,⟨wp,hit.base,?_,?_,hit.child,
    hit.other,hit.key,mask,hit.table,hit.dest⟩,mem⟩
  · change v.getMem (v.getReg .x18) = v.getMem _
    rw [hit.other]
  · change v.getMem (v.getReg .x18+8) = v.getMem _
    rw [hit.other]

#print axioms Cursor.load

end

end Alias29.U2752.Signer.Scan.OwnerPath
