import DivideFacts

namespace Alias29.U2752.ExtractRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody Alias29.U2752.DivideRun
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def extractCode : List (BitVec 32) :=
  [ld 19 12 8, ld 21 12 16, ld 22 12 24, andi 20 19 63, shr 19 19 6,
   shl 19 19 3, addi 19 19 80, ld 23 19 0, ld 24 19 8, branch 0 20 0 9,
   sub 6 0 20, ld 7 19 16, lsr 23 23 20, lsl 8 24 6, bor 23 23 8,
   lsr 24 24 20, lsl 7 7 6, bor 24 24 7]

theorem extractCode_image : extractCode = Alias29.U2752.Verifier.extract := by rfl

theorem sx8 : signExtend12 8#12 = 8#64 := by decide
theorem sx16 : signExtend12 16#12 = 16#64 := by decide
theorem sx24 : signExtend12 24#12 = 24#64 := by decide
theorem sx0 : signExtend12 0#12 = 0#64 := by decide
theorem sx63 : signExtend12 63#12 = 63#64 := by decide
theorem sx80 : signExtend12 80#12 = 80#64 := by decide

variable {im : Image} {s : MachineState}

def q1 (s : MachineState) := execInstrBr s (.LD .x19 .x12 8#12)
def q2 (s : MachineState) := execInstrBr (q1 s) (.LD .x21 .x12 16#12)
def q3 (s : MachineState) := execInstrBr (q2 s) (.LD .x22 .x12 24#12)
def q4 (s : MachineState) := execInstrBr (q3 s) (.ANDI .x20 .x19 63#12)
def q5 (s : MachineState) := execInstrBr (q4 s) (.SRLI .x19 .x19 6#6)
def q6 (s : MachineState) := execInstrBr (q5 s) (.SLLI .x19 .x19 3#6)
def q7 (s : MachineState) := execInstrBr (q6 s) (.ADDI .x19 .x19 80#12)
def q8 (s : MachineState) := execInstrBr (q7 s) (.LD .x23 .x19 0#12)
def q9 (s : MachineState) := execInstrBr (q8 s) (.LD .x24 .x19 8#12)
def q10 (s : MachineState) := execInstrBr (q9 s) (.BEQ .x20 .x0 36#13)
def q11 (s : MachineState) := execInstrBr (q10 s) (.SUB .x6 .x0 .x20)
def q12 (s : MachineState) := execInstrBr (q11 s) (.LD .x7 .x19 16#12)
def q13 (s : MachineState) := execInstrBr (q12 s) (.SRL .x23 .x23 .x20)
def q14 (s : MachineState) := execInstrBr (q13 s) (.SLL .x8 .x24 .x6)
def q15 (s : MachineState) := execInstrBr (q14 s) (.OR .x23 .x23 .x8)
def q16 (s : MachineState) := execInstrBr (q15 s) (.SRL .x24 .x24 .x20)
def q17 (s : MachineState) := execInstrBr (q16 s) (.SLL .x7 .x7 .x6)
def q18 (s : MachineState) := execInstrBr (q17 s) (.OR .x24 .x24 .x7)

theorem q1_eq (s : MachineState) : q1 s = execInstrBr s (.LD .x19 .x12 8#12) := rfl
theorem q2_eq (s : MachineState) : q2 s = execInstrBr (q1 s) (.LD .x21 .x12 16#12) := rfl
theorem q3_eq (s : MachineState) : q3 s = execInstrBr (q2 s) (.LD .x22 .x12 24#12) := rfl
theorem q4_eq (s : MachineState) : q4 s = execInstrBr (q3 s) (.ANDI .x20 .x19 63#12) := rfl
theorem q5_eq (s : MachineState) : q5 s = execInstrBr (q4 s) (.SRLI .x19 .x19 6#6) := rfl
theorem q6_eq (s : MachineState) : q6 s = execInstrBr (q5 s) (.SLLI .x19 .x19 3#6) := rfl
theorem q7_eq (s : MachineState) : q7 s = execInstrBr (q6 s) (.ADDI .x19 .x19 80#12) := rfl
theorem q8_eq (s : MachineState) : q8 s = execInstrBr (q7 s) (.LD .x23 .x19 0#12) := rfl
theorem q9_eq (s : MachineState) : q9 s = execInstrBr (q8 s) (.LD .x24 .x19 8#12) := rfl
theorem q10_eq (s : MachineState) : q10 s = execInstrBr (q9 s) (.BEQ .x20 .x0 36#13) := rfl
theorem q11_eq (s : MachineState) : q11 s = execInstrBr (q10 s) (.SUB .x6 .x0 .x20) := rfl
theorem q12_eq (s : MachineState) : q12 s = execInstrBr (q11 s) (.LD .x7 .x19 16#12) := rfl
theorem q13_eq (s : MachineState) : q13 s = execInstrBr (q12 s) (.SRL .x23 .x23 .x20) := rfl
theorem q14_eq (s : MachineState) : q14 s = execInstrBr (q13 s) (.SLL .x8 .x24 .x6) := rfl
theorem q15_eq (s : MachineState) : q15 s = execInstrBr (q14 s) (.OR .x23 .x23 .x8) := rfl
theorem q16_eq (s : MachineState) : q16 s = execInstrBr (q15 s) (.SRL .x24 .x24 .x20) := rfl
theorem q17_eq (s : MachineState) : q17 s = execInstrBr (q16 s) (.SLL .x7 .x7 .x6) := rfl
theorem q18_eq (s : MachineState) : q18 s = execInstrBr (q17 s) (.OR .x24 .x24 .x7) := rfl

attribute [irreducible] q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18

theorem ex_ld (t : MachineState) (rd rs : Reg) (off : BitVec 12) :
    execInstrBr t (.LD rd rs off) =
      (t.setReg rd (t.getMem (t.getReg rs + signExtend12 off))).setPC (t.pc + 4) := rfl
theorem ex_andi (t : MachineState) (rd rs : Reg) (imm : BitVec 12) :
    execInstrBr t (.ANDI rd rs imm) =
      (t.setReg rd (t.getReg rs &&& signExtend12 imm)).setPC (t.pc + 4) := rfl
theorem ex_srli (t : MachineState) (rd rs : Reg) (sh : BitVec 6) :
    execInstrBr t (.SRLI rd rs sh) =
      (t.setReg rd (t.getReg rs >>> sh.toNat)).setPC (t.pc + 4) := rfl
theorem ex_slli (t : MachineState) (rd rs : Reg) (sh : BitVec 6) :
    execInstrBr t (.SLLI rd rs sh) =
      (t.setReg rd (t.getReg rs <<< sh.toNat)).setPC (t.pc + 4) := rfl
theorem ex_addi (t : MachineState) (rd rs : Reg) (imm : BitVec 12) :
    execInstrBr t (.ADDI rd rs imm) =
      (t.setReg rd (t.getReg rs + signExtend12 imm)).setPC (t.pc + 4) := rfl
theorem ex_sub (t : MachineState) (rd a b : Reg) :
    execInstrBr t (.SUB rd a b) = (t.setReg rd (t.getReg a - t.getReg b)).setPC (t.pc + 4) := rfl
theorem ex_srl (t : MachineState) (rd a b : Reg) :
    execInstrBr t (.SRL rd a b) =
      (t.setReg rd (t.getReg a >>> ((t.getReg b).toNat % 64))).setPC (t.pc + 4) := rfl
theorem ex_sll (t : MachineState) (rd a b : Reg) :
    execInstrBr t (.SLL rd a b) =
      (t.setReg rd (t.getReg a <<< ((t.getReg b).toNat % 64))).setPC (t.pc + 4) := rfl
theorem ex_or (t : MachineState) (rd a b : Reg) :
    execInstrBr t (.OR rd a b) = (t.setReg rd (t.getReg a ||| t.getReg b)).setPC (t.pc + 4) := rfl

theorem gs_eq (t : MachineState) (rd : Reg) (v : Word) (p : Word) (h : rd ≠ .x0) :
    ((t.setReg rd v).setPC p).getReg rd = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

theorem gs_ne (t : MachineState) (rd r : Reg) (v : Word) (p : Word) (h : r ≠ rd) :
    ((t.setReg rd v).setPC p).getReg r = t.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]

theorem gs_mem (t : MachineState) (rd : Reg) (v : Word) (p : Word) (a : Word) :
    ((t.setReg rd v).setPC p).getMem a = t.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem gs_pc (t : MachineState) (rd : Reg) (v : Word) (p : Word) :
    ((t.setReg rd v).setPC p).pc = p := rfl

theorem hx0 (t : MachineState) : t.getReg .x0 = 0#64 := rfl


def aW (s : MachineState) : Word := s.getMem (s.getReg .x12 + 8#64)
def aA (s : MachineState) : Word := ((aW s >>> 6) <<< 3) + 80#64
def oo (s : MachineState) : Word := aW s &&& 63#64

theorem ld_ok (t : MachineState) (rd rs : Reg) (off : BitVec 12) (a : Word)
    (h : accessValid a 8 = true) (ha : t.getReg rs + signExtend12 off = a) :
    ordinaryStep t (.base (.LD rd rs off)) = some (execInstrBr t (.LD rd rs off)) := by
  apply if_pos
  show accessValid (t.getReg rs + signExtend12 off) 8 = true
  rw [ha]
  exact h

theorem q10_reg (t : MachineState) (i : Reg) : (q10 t).getReg i = (q9 t).getReg i := by
  rw [q10_eq]; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem q10_mem (t : MachineState) (p : Word) : (q10 t).getMem p = (q9 t).getMem p := by
  rw [q10_eq]; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]

attribute [local simp] q1_eq q2_eq q3_eq q4_eq q5_eq q6_eq q7_eq q8_eq q9_eq q11_eq q12_eq q13_eq
  q14_eq q15_eq q16_eq q17_eq q18_eq ex_ld ex_andi ex_srli ex_slli ex_addi ex_sub ex_srl ex_sll
  ex_or gs_eq gs_ne gs_mem gs_pc hx0 q10_reg q10_mem sx8 sx16 sx24 sx0 sx63 sx80 aA aW oo
  BitVec.add_zero add_zero MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

theorem q9_pc (s : MachineState) :
    (q9 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by
  simp <;> bv_omega

theorem q9_x19 : (q9 s).getReg .x19 = aA s := by simp
theorem q9_x20 : (q9 s).getReg .x20 = oo s := by simp
theorem q9_x21 : (q9 s).getReg .x21 = s.getMem (s.getReg .x12 + 16#64) := by simp
theorem q9_x22 : (q9 s).getReg .x22 = s.getMem (s.getReg .x12 + 24#64) := by simp
theorem q9_x23 : (q9 s).getReg .x23 = s.getMem (aA s) := by simp
theorem q9_x24 : (q9 s).getReg .x24 = s.getMem (aA s + 8#64) := by simp

theorem q10_taken (t : MachineState) (h : oo t = 0#64) : (q10 t).pc = t.pc + 72#64 := by
  have hb : ((q9 t).getReg .x20 == (q9 t).getReg .x0) = true := by
    rw [q9_x20, hx0, h]; simp
  have sx : signExtend13 36#13 = 36#64 := by decide
  rw [q10_eq, execInstrBr, if_pos hb, show ((q9 t).setPC ((q9 t).pc + signExtend13 36#13)).pc =
    (q9 t).pc + signExtend13 36#13 from rfl, sx, q9_pc]
  bv_omega

theorem q10_fall (t : MachineState) (h : oo t ≠ 0#64) : (q10 t).pc = t.pc + 40#64 := by
  have hb : ¬ ((q9 t).getReg .x20 == (q9 t).getReg .x0) = true := by
    rw [q9_x20, hx0]; simpa using h
  rw [q10_eq, execInstrBr, if_neg hb]
  show (q9 t).pc + 4 = t.pc + 40#64
  rw [q9_pc]
  bv_omega

theorem q18_pc (s : MachineState) : (q18 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64
    + 4#64 + 4#64 + 4#64 := by
  simp <;> bv_omega

theorem q18_pc_fall (t : MachineState) (h : (q10 t).pc = t.pc + 40#64) : (q18 t).pc = t.pc + 72#64 := by
  rw [q18_pc, h]; bv_omega

theorem q18_x19 : (q18 s).getReg .x19 = aA s := by simp
theorem q18_x20 : (q18 s).getReg .x20 = oo s := by simp
theorem q18_x21 : (q18 s).getReg .x21 = s.getMem (s.getReg .x12 + 16#64) := by simp
theorem q18_x22 : (q18 s).getReg .x22 = s.getMem (s.getReg .x12 + 24#64) := by simp
theorem q18_x23 : (q18 s).getReg .x23 =
    (s.getMem (aA s) >>> ((oo s).toNat % 64)) |||
      (s.getMem (aA s + 8#64) <<< ((0#64 - oo s).toNat % 64)) := by simp
theorem q18_x24 : (q18 s).getReg .x24 =
    (s.getMem (aA s + 8#64) >>> ((oo s).toNat % 64)) |||
      (s.getMem (aA s + 16#64) <<< ((0#64 - oo s).toNat % 64)) := by simp

theorem q18_mem (s : MachineState) (p : Word) : (q18 s).getMem p = s.getMem p := by simp
theorem q10_mem' (s : MachineState) (p : Word) : (q10 s).getMem p = s.getMem p := by simp

theorem q18_other (i : Reg) (h6 : i ≠ .x6) (h7 : i ≠ .x7) (h8 : i ≠ .x8) (h19 : i ≠ .x19)
    (h20 : i ≠ .x20) (h21 : i ≠ .x21) (h22 : i ≠ .x22) (h23 : i ≠ .x23) (h24 : i ≠ .x24) :
    (q18 s).getReg i = s.getReg i := by
  simp [Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h19, Ne.symm h20, Ne.symm h21,
    Ne.symm h22, Ne.symm h23, Ne.symm h24]

theorem q10_other (i : Reg) (h6 : i ≠ .x6) (h7 : i ≠ .x7) (h8 : i ≠ .x8) (h19 : i ≠ .x19)
    (h20 : i ≠ .x20) (h21 : i ≠ .x21) (h22 : i ≠ .x22) (h23 : i ≠ .x23) (h24 : i ≠ .x24) :
    (q10 s).getReg i = s.getReg i := by
  simp [Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h19, Ne.symm h20, Ne.symm h21,
    Ne.symm h22, Ne.symm h23, Ne.symm h24]

theorem pc_add4 (a b : Word) (c d : Nat) (h : a = b + BitVec.ofNat 64 c) (hd : c + 4 = d) :
    a + 4 = b + BitVec.ofNat 64 d := by
  subst h; subst hd; bv_omega

theorem pcT10 (t : MachineState) (b : Word) (h : t.pc = b + 40#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT11 (t : MachineState) (b : Word) (h : t.pc = b + 44#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT12 (t : MachineState) (b : Word) (h : t.pc = b + 48#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT13 (t : MachineState) (b : Word) (h : t.pc = b + 52#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT14 (t : MachineState) (b : Word) (h : t.pc = b + 56#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT15 (t : MachineState) (b : Word) (h : t.pc = b + 60#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT16 (t : MachineState) (b : Word) (h : t.pc = b + 64#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem pcT17 (t : MachineState) (b : Word) (h : t.pc = b + 68#64) :
    t.pc = b + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 := by
  rw [h]; bv_omega

theorem q11_x19 : (q11 s).getReg .x19 = aA s := by simp

theorem q11_pc (t : MachineState) : (q11 t).pc = (q10 t).pc + 4 := by
  rw [q11_eq, ex_sub, gs_pc]

theorem q12_pc (t : MachineState) : (q12 t).pc = (q11 t).pc + 4 := by
  rw [q12_eq, ex_ld, gs_pc]

theorem q13_pc (t : MachineState) : (q13 t).pc = (q12 t).pc + 4 := by
  rw [q13_eq, ex_srl, gs_pc]

theorem q14_pc (t : MachineState) : (q14 t).pc = (q13 t).pc + 4 := by
  rw [q14_eq, ex_sll, gs_pc]

theorem q15_pc (t : MachineState) : (q15 t).pc = (q14 t).pc + 4 := by
  rw [q15_eq, ex_or, gs_pc]

theorem q16_pc (t : MachineState) : (q16 t).pc = (q15 t).pc + 4 := by
  rw [q16_eq, ex_srl, gs_pc]

theorem q17_pc (t : MachineState) : (q17 t).pc = (q16 t).pc + 4 := by
  rw [q17_eq, ex_sll, gs_pc]

end Alias29.U2752.ExtractRun
