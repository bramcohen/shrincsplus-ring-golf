import LeafChain2752
import LeafCoefficients2752

/-! Entry to the first chain of an HT3 coefficient group. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

def leafRegs : List Reg := [.x6,.x9,.x20,.x24,.x28]
def base (i : Word) := ((945 * i) <<< 4) + 0x830000
def extra (i : Word) := ((945 * i) <<< 2) + 0xe40000

structure LeafExit (s t : MachineState) (sign : Bool) : Prop where
  pc : t.pc = chain sign
  regs : RegsPreserved leafRegs s t
  mem : t.mem = s.mem
  first : t.getReg .x9 = 0
  ends : t.getReg .x28 = 0x6000
  ptrs : sign = true → t.getReg .x24 = base (s.getReg .x4) ∧ t.getReg .x6 = extra (s.getReg .x4)

abbrev leafK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.c 0#64), r28 := (.c 0x6000#64) }, [], []⟩, (.c 0x1844#64), .fuel, 2, 2⟩
theorem leafK : (symRun {} (leafCode false) 6204 2) = some leafK.res := by rfl
abbrev leafS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.c 0x3b1#64) (.reg .x4))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.bin .sll e0 (.c 2#64)) (.c 0xe40000#64)), r9 := (.c 0#64), r20 := (.c 0xe40000#64), r24 := (.bin .add (.bin .sll e0 (.c 4#64)) (.c 0x830000#64)), r28 := (.c 0x6000#64) }, [], []⟩, (.c 0x5f24#64), .fuel, 10, 13⟩
theorem leafS : (symRun {} (leafCode true) 24316 10) = some leafS.res := by rfl

variable {sign : Bool} {s t : MachineState}

theorem leaf_run (pc : s.pc = leaf sign) :
    ∃ t, Steps (image sign) s (if sign then 10 else 2) (if sign then 13 else 2) t ∧
      LeafExit s t sign := by
  cases sign
  · exact ⟨_,symRun_sound leafK (leaf_at false) s pc True.intro,
      rfl,SymState.regsPreserved rfl _ _,rfl,rfl,rfl,by simp⟩
  · exact ⟨_,symRun_sound leafS (leaf_at true) s pc True.intro,
      rfl,SymState.regsPreserved rfl _ _,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

private theorem to_leaf (pc : s.pc = coefficient sign + 60) (src : s.getReg .x10 = 0x2000) :
    Steps (image sign) s 1 1 ((s.setReg .x12 0x2040).setPC (leaf sign)) := by
  have f : fetch (image sign) s = some (.base (.ADDI .x12 .x10 64)) :=
    (CodeAt.fetch_at (coef_at sign) 15 0x04050613 rfl s pc).trans rfl
  refine .step f ?_ (.refl _)
  rw [classify_sound (m := .alu .x12 .add (.reg .x10) (.imm 64)) rfl, Micro.exec,
    BinOp.eval, Src.eval, Src.eval, pc, src]
  cases sign <;> rfl

def toMarkRegs : List Reg := .x12 :: (coefRegs ++ leafRegs ++ chainRegs)
def steps (sign : Bool) (n k : Nat) :=
  (10+45*n)*k + 1 + (if sign then 10 else 2) + (22+46*k)
def cycles (sign : Bool) (n k : Nat) :=
  (10+66*n)*k + 1 + (if sign then 13 else 2) + (25+67*k)

structure Entry (s : MachineState) (sign : Bool) (n k : Nat) : Prop extends Constants s where
  pc : s.pc = coefficient sign
  src : s.getReg .x10 = 0x2000
  answers : s.getReg .x12 = limb n
  start : s.getReg .x8 = 0x5000
  count : s.getReg .x30 = BitVec.ofNat 64 k

structure Exit (s t : MachineState) (sign : Bool) (n k : Nat) : Prop where
  pc : t.pc = mark sign
  regs : RegsPreserved toMarkRegs s t
  frame : ∀ a, OutsidePacket a → OutsideCoeffs a → t.getMem a = s.getMem a
  first : t.getReg .x9 = 0
  dst : t.getReg .x12 = 0x2040
  ends : t.getReg .x28 = 0x6000
  ptrs : sign = true → t.getReg .x24 = base (s.getReg .x4) ∧ t.getReg .x6 = extra (s.getReg .x4)
  stop : t.getReg .x8 = coeff k
  /-- Just before evaluation, memory is exactly the long-division result. -/
  eval : ∃ u, u.mem = convert n k 0 s.mem ∧ u.getReg .x9 = 0 ∧
    u.getReg .x4 = s.getReg .x4 ∧ u.getReg .x27 = s.getReg .x27 ∧
    u.getReg .x26 = 131 ∧ ChainExit u t sign k

theorem run {n k : Nat} (answers : 0 < n ∧ n ≤ 104) (digits : 0 < k ∧ k ≤ 25)
    (h : Entry s sign n k) :
    ∃ t, Steps (image sign) s (steps sign n k) (cycles sign n k) t ∧ Exit s t sign n k := by
  have pc : s.pc = coefPC sign k := by
    rw [coefPC, if_neg (by omega : k ≠ 0)]
    exact h.pc
  obtain ⟨u,r,upc,ur,u8,um,conv⟩ := convert_run (i := 0) k (by omega) answers.1 answers.2
    pc h.start h.count h.answers h.toConstants
  rw [Nat.zero_add] at u8
  have q := to_leaf upc ((ur _ (by decide)).trans h.src)
  let v := (u.setReg .x12 0x2040).setPC (leaf sign)
  obtain ⟨w,y,done⟩ := leaf_run (s := v) (sign := sign) rfl
  have reg : RegsPreserved [.x12] u v := by
    intro x hx
    have ne : Reg.x12 ≠ x := by rintro rfl; exact hx (by decide)
    exact MachineState.getReg_setReg_ne _ _ _ _ ne
  have kept : RegsPreserved (.x12 :: (coefRegs ++ leafRegs)) s w :=
    (ur.trans reg (c := .x12 :: coefRegs) (by decide) (by decide)).trans done.regs
      (by decide) (by decide)
  have w8 : w.getReg .x8 = coeff k := (done.regs _ (by decide)).trans u8
  obtain ⟨t,z,exit⟩ := chain_run done.pc digits.1 digits.2 w8 ((kept _ (by decide)).trans h.src)
  refine ⟨t, ((r.trans q).trans y).trans z, exit.pc,
    kept.trans exit.regs (by decide) (by decide),?_,
    (exit.regs _ (by decide)).trans done.first,
    (exit.regs _ (by decide)).trans (done.regs _ (by decide)),
    (exit.regs _ (by decide)).trans done.ends,?_,
    (exit.regs _ (by decide)).trans w8,⟨w, done.mem.trans conv, done.first, kept _ (by decide),
      kept _ (by decide), (kept _ (by decide)).trans h.radix, exit⟩⟩
  · intro a p c
    exact (exit.frame a p).trans ((congrFun done.mem a).trans (um a c))
  · intro hs
    rw [exit.regs .x24 (by decide), exit.regs .x6 (by decide), ← ur .x4 (by decide)]
    exact done.ptrs hs

/-- The first chain has 42 marks, numbered 0 through 41.
The three result words depend only on the input memory and group position. -/
theorem Exit.first_mark {n k : Nat} (out : Exit s t sign n k) :
    t.getReg .x29 = 0 ∧ t.getReg .x23 = 41 ∧
    t.getReg .x30 = (s.getReg .x4 <<< 16 ||| 0x3000) ∧
    acc t = horner (words {s with mem := convert n k 0 s.mem})
      (22 * s.getReg .x27 + 1) 131 k (0,0,0) := by
  obtain ⟨u, mem, first, ix, pos, radix, path⟩ := out.eval
  refine ⟨path.step, ?_, ?_, ?_⟩
  · rw [path.last, first]
    decide
  · rw [path.hdr, header, first, ix]
    exact BitVec.or_zero
  · have eq : words u = words {s with mem := convert n k 0 s.mem} := by
      unfold words MachineState.getMem
      rw [mem]
    rw [path.value, eq, evalPoint, first, pos, radix, add_zero]

/-- Full groups use 13 answers and 25 coefficients. The final four
leaves use five answers and nine coefficients. -/
theorem group_costs :
    steps false 104 25 = 118425 ∧ cycles false 104 25 = 173553 ∧
    steps true 104 25 = 118433 ∧ cycles true 104 25 = 173564 ∧
    steps false 40 9 = 16729 ∧ cycles false 40 9 = 24481 ∧
    steps true 40 9 = 16737 ∧ cycles true 40 9 = 24492 := by decide

#print axioms group_costs
#print axioms Exit.first_mark
#print axioms leaf_run
#print axioms run
end Alias29.U2752.LeafPoly
