import DivideLoop

namespace Alias29.U2752.DivideRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody Alias29.U2752.DivideLoop
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def prologueCode : List (BitVec 32) := [ld 15 12 0, mv 16 11, mv 17 0, mv 26 0]

open Alias29.U2752.Verifier in
def trimCode : List (BitVec 32) :=
  [reg 3 18 6 11 0, branch 1 18 0 3, branch 0 11 31 2, addi 11 11 (-4)]

theorem divideCode_image :
    prologueCode ++ loopCode ++ trimCode = Alias29.U2752.Verifier.divide := by rfl

variable {im : Image} {s : MachineState}

def pr1 (s : MachineState) := execInstrBr s (.LD .x15 .x12 0)
def pr2 (s : MachineState) := execInstrBr (pr1 s) (.ADDI .x16 .x11 0#12)
def pr3 (s : MachineState) := execInstrBr (pr2 s) (.ADDI .x17 .x0 0#12)
def prEnd (s : MachineState) := execInstrBr (pr3 s) (.ADDI .x26 .x0 0#12)

theorem prEnd_pc (s : MachineState) : (prEnd s).pc = s.pc + 16#64 := by
  simp only [prEnd, pr3, pr2, pr1, execInstrBr]
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp only [BitVec.add_assoc]
  rfl

theorem prEnd_mem (s : MachineState) (a : Word) : (prEnd s).getMem a = s.getMem a := by
  simp only [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getMem_setPC,
    MachineState.getMem_setReg]

theorem prEnd_word (s : MachineState) (a : Word) : (prEnd s).getWord32 a = s.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, prEnd_mem]

theorem prEnd_x15 (s : MachineState) : (prEnd s).getReg .x15 = s.getMem (s.getReg .x12) := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z,
    MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x15) (by decide)]

theorem prEnd_x16 (s : MachineState) : (prEnd s).getReg .x16 = s.getReg .x11 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z,
    MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x16) (by decide)]

theorem prEnd_x17 (s : MachineState) : (prEnd s).getReg .x17 = 0#64 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, z]
  rfl

theorem prEnd_x26 (s : MachineState) : (prEnd s).getReg .x26 = 0#64 := by
  have z := se0'
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_eq, z]
  rfl

theorem prEnd_other (s : MachineState) (i : Reg) (h15 : i ≠ .x15) (h16 : i ≠ .x16)
    (h17 : i ≠ .x17) (h26 : i ≠ .x26) : (prEnd s).getReg i = s.getReg i := by
  simp [prEnd, pr3, pr2, pr1, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h15,
    Ne.symm h16, Ne.symm h17, Ne.symm h26]

def tr1 (s : MachineState) := execInstrBr s (.LWU .x18 .x11 0)

theorem tr1_pc (s : MachineState) : (tr1 s).pc = s.pc + 4#64 := rfl

theorem tr1_mem (s : MachineState) (a : Word) : (tr1 s).getMem a = s.getMem a := by
  simp only [tr1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem tr1_word (s : MachineState) (a : Word) : (tr1 s).getWord32 a = s.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, tr1_mem]

theorem tr1_x18 (s : MachineState) :
    (tr1 s).getReg .x18 = (s.getWord32 (s.getReg .x11)).zeroExtend 64 := by
  have z := se0'
  simp [tr1, execInstrBr, MachineState.getReg_setReg_eq, z]

theorem tr1_other (s : MachineState) (i : Reg) (h : i ≠ .x18) :
    (tr1 s).getReg i = s.getReg i := by
  simp [tr1, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h]

theorem zext_eq_zero (w : BitVec 32) :
    (w.zeroExtend 64 = 0#64) ↔ w = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth] at h1
    have hw := w.isLt
    have h2 : (0#64).toNat = 0 := rfl
    have h3 : (0#32).toNat = 0 := rfl
    rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
    rw [h3]
    exact h1
  · intro h
    subst h
    rfl

theorem word_setPC (t : MachineState) (p : Word) (a : Word) :
    (t.setPC p).getWord32 a = t.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, MachineState.getMem_setPC]

theorem word_setReg (t : MachineState) (r : Reg) (v : Word) (a : Word) :
    (t.setReg r v).getWord32 a = t.getWord32 a := by
  rw [getWord32_eq, getWord32_eq, MachineState.getMem_setReg]

def bn (t : MachineState) := execInstrBr t (.BNE .x18 .x0 0xc#13)
def be (t : MachineState) := execInstrBr t (.BEQ .x11 .x31 8#13)
def ad (t : MachineState) := execInstrBr t (.ADDI .x11 .x11 0xffc#12)

theorem bn_reg (t : MachineState) (i : Reg) : (bn t).getReg i = t.getReg i := by
  unfold bn; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem be_reg (t : MachineState) (i : Reg) : (be t).getReg i = t.getReg i := by
  unfold be; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem bn_word (t : MachineState) (a : Word) : (bn t).getWord32 a = t.getWord32 a := by
  unfold bn; simp only [execInstrBr]; split_ifs <;> simp only [word_setPC]

theorem be_word (t : MachineState) (a : Word) : (be t).getWord32 a = t.getWord32 a := by
  unfold be; simp only [execInstrBr]; split_ifs <;> simp only [word_setPC]

theorem ad_word (t : MachineState) (a : Word) : (ad t).getWord32 a = t.getWord32 a := by
  unfold ad; simp only [execInstrBr, word_setPC, word_setReg]

theorem ad_pc (t : MachineState) : (ad t).pc = t.pc + 4#64 := rfl

theorem ad_x11 (t : MachineState) : (ad t).getReg .x11 = t.getReg .x11 - 4#64 := by
  have h : signExtend12 0xffc#12 = -4#64 := by decide
  simp [ad, execInstrBr, MachineState.getReg_setReg_eq, h, BitVec.sub_eq_add_neg]

theorem ad_other (t : MachineState) (i : Reg) (h : i ≠ .x11) : (ad t).getReg i = t.getReg i := by
  simp [ad, execInstrBr, MachineState.getReg_setReg_ne, Ne.symm h]

theorem bn_taken (t : MachineState) (h : t.getReg .x18 ≠ 0#64) :
    (bn t).pc = t.pc + 12#64 := by
  have h0 : t.getReg .x0 = 0#64 := rfl
  have sx : signExtend13 0xc#13 = 12#64 := by decide
  have hb : (t.getReg .x18 != t.getReg .x0) = true := by simp [h0, h]
  unfold bn
  rw [execInstrBr, if_pos hb, ← sx]
  rfl

theorem bn_fall (t : MachineState) (h : t.getReg .x18 = 0#64) :
    (bn t).pc = t.pc + 4#64 := by
  have h0 : t.getReg .x0 = 0#64 := rfl
  have hb : ¬ (t.getReg .x18 != t.getReg .x0) = true := by simp [h0, h]
  unfold bn
  rw [execInstrBr, if_neg hb]
  rfl

theorem be_taken (t : MachineState) (h : t.getReg .x11 = t.getReg .x31) :
    (be t).pc = t.pc + 8#64 := by
  have sx : signExtend13 8#13 = 8#64 := by decide
  have hb : (t.getReg .x11 == t.getReg .x31) = true := by simp [h]
  unfold be
  rw [execInstrBr, if_pos hb, ← sx]
  rfl

theorem be_fall (t : MachineState) (h : t.getReg .x11 ≠ t.getReg .x31) :
    (be t).pc = t.pc + 4#64 := by
  have hb : ¬ (t.getReg .x11 == t.getReg .x31) = true := by simp [h]
  unfold be
  rw [execInstrBr, if_neg hb]
  rfl

end Alias29.U2752.DivideRun
