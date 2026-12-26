import DivideRun

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the straight-line `extract` of the image's `expand` loop
(VerifierImageCode 120-126), unpack step 3, executed instruction by instruction.
Statement first: `extract_run`: from `CodeAt im s.pc extractCode` (18 words: `ld x19,8(x12);
ld x21,16(x12); ld x22,24(x12); andi x20,x19,63; srli x19,x19,6; slli x19,x19,3; addi x19,x19,80;
ld x23,0(x19); ld x24,8(x19); beq x20,x0,+36; sub x6,x0,x20; ld x7,16(x19); srl x23,x23,x20;
sll x8,x24,x6; or x23,x23,x8; srl x24,x24,x20; sll x7,x7,x6; or x24,x24,x7`) and the
accessibility of the loads (`x12+8`, `x12+16`, `x12+24`, `aA s`, `aA s + 8`, and `aA s + 16` when
the offset is nonzero), some `Steps im s k c u` with `u.pc = s.pc + 72`, where, with
`a = getMem (x12+8)`, `o = a &&& 63`, `aA s = ((a >>> 6) <<< 3) + 80` and `lo, mid, hi` the three
doublewords at `aA s`, `+8`, `+16`:
`x19 = aA s`, `x20 = o`, `x21`, `x22` the doublewords at `x12+16`, `x12+24`,
`x23 = lo` and `x24 = mid` if `o = 0`, else `x23 = (lo >>> o) ||| (mid <<< (0 - o))` and
`x24 = (mid >>> o) ||| (hi <<< (0 - o))` (shift amounts taken mod 64 as the machine does);
the stored words and the registers other than `x6 x7 x8 x19..x24` are unchanged.
`extractCode_image`: it is `Verifier.extract`. The hypotheses are jointly satisfiable: readable
descriptor and strip words, any `o`. -/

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

theorem extract_run (hc : CodeAt im s.pc extractCode)
    (v1 : accessValid (s.getReg .x12 + 8#64) 8 = true)
    (v2 : accessValid (s.getReg .x12 + 16#64) 8 = true)
    (v3 : accessValid (s.getReg .x12 + 24#64) 8 = true)
    (v4 : accessValid (aA s) 8 = true) (v5 : accessValid (aA s + 8#64) 8 = true)
    (v6 : oo s ≠ 0#64 → accessValid (aA s + 16#64) 8 = true) :
    ∃ k c u, Steps im s k c u ∧ u.pc = s.pc + 72#64 ∧
      u.getReg .x19 = aA s ∧ u.getReg .x20 = oo s ∧
      u.getReg .x21 = s.getMem (s.getReg .x12 + 16#64) ∧
      u.getReg .x22 = s.getMem (s.getReg .x12 + 24#64) ∧
      u.getReg .x23 = (if oo s = 0#64 then s.getMem (aA s) else
        (s.getMem (aA s) >>> ((oo s).toNat % 64)) |||
          (s.getMem (aA s + 8#64) <<< ((0#64 - oo s).toNat % 64))) ∧
      u.getReg .x24 = (if oo s = 0#64 then s.getMem (aA s + 8#64) else
        (s.getMem (aA s + 8#64) >>> ((oo s).toNat % 64)) |||
          (s.getMem (aA s + 16#64) <<< ((0#64 - oo s).toNat % 64))) ∧
      (∀ i, i ≠ .x6 → i ≠ .x7 → i ≠ .x8 → i ≠ .x19 → i ≠ .x20 → i ≠ .x21 → i ≠ .x22 →
        i ≠ .x23 → i ≠ .x24 → u.getReg i = s.getReg i) ∧
      (∀ p, u.getMem p = s.getMem p) := by
  have x12_1 : (q1 s).getReg .x12 = s.getReg .x12 := by simp
  have x12_2 : (q2 s).getReg .x12 = s.getReg .x12 := by simp
  have x19_7 : (q7 s).getReg .x19 = aA s := by simp
  have x19_8 : (q8 s).getReg .x19 = aA s := by simp
  have p1 : (q1 s).pc = s.pc + 4#64 := by simp <;> bv_omega
  have p2 : (q2 s).pc = s.pc + 4#64 + 4#64 := by simp <;> bv_omega
  have p3 : (q3 s).pc = s.pc + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p4 : (q4 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p5 : (q5 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p6 : (q6 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p7 : (q7 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have p8 : (q8 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by simp <;> bv_omega
  have f1 : fetch im s = some (.base (.LD .x19 .x12 8#12)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (q1 s) = some (.base (.LD .x21 .x12 16#12)) :=
    (hc.tail.fetch (q1 s) p1).trans rfl
  have f3 : fetch im (q2 s) = some (.base (.LD .x22 .x12 24#12)) :=
    (hc.tail.tail.fetch (q2 s) p2).trans rfl
  have f4 : fetch im (q3 s) = some (.base (.ANDI .x20 .x19 63#12)) :=
    (hc.tail.tail.tail.fetch (q3 s) p3).trans rfl
  have f5 : fetch im (q4 s) = some (.base (.SRLI .x19 .x19 6#6)) :=
    (hc.tail.tail.tail.tail.fetch (q4 s) p4).trans rfl
  have f6 : fetch im (q5 s) = some (.base (.SLLI .x19 .x19 3#6)) :=
    (hc.tail.tail.tail.tail.tail.fetch (q5 s) p5).trans rfl
  have f7 : fetch im (q6 s) = some (.base (.ADDI .x19 .x19 80#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.fetch (q6 s) p6).trans rfl
  have f8 : fetch im (q7 s) = some (.base (.LD .x23 .x19 0#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.fetch (q7 s) p7).trans rfl
  have f9 : fetch im (q8 s) = some (.base (.LD .x24 .x19 8#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q8 s) p8).trans rfl
  have f10 : fetch im (q9 s) = some (.base (.BEQ .x20 .x0 36#13)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q9 s) (q9_pc s)).trans rfl
  have s1 : ordinaryStep s (.base (.LD .x19 .x12 8#12)) = some (q1 s) :=
    (ld_ok s _ _ _ _ v1 (by rw [sx8])).trans (by rw [q1_eq])
  have s2 : ordinaryStep (q1 s) (.base (.LD .x21 .x12 16#12)) = some (q2 s) :=
    (ld_ok (q1 s) _ _ _ _ v2 (by rw [sx16, x12_1])).trans (by rw [q2_eq])
  have s3 : ordinaryStep (q2 s) (.base (.LD .x22 .x12 24#12)) = some (q3 s) :=
    (ld_ok (q2 s) _ _ _ _ v3 (by rw [sx24, x12_2])).trans (by rw [q3_eq])
  have s4 : ordinaryStep (q3 s) (.base (.ANDI .x20 .x19 63#12)) = some (q4 s) := by
    rw [q4_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s5 : ordinaryStep (q4 s) (.base (.SRLI .x19 .x19 6#6)) = some (q5 s) := by
    rw [q5_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s6 : ordinaryStep (q5 s) (.base (.SLLI .x19 .x19 3#6)) = some (q6 s) := by
    rw [q6_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s7 : ordinaryStep (q6 s) (.base (.ADDI .x19 .x19 80#12)) = some (q7 s) := by
    rw [q7_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s8 : ordinaryStep (q7 s) (.base (.LD .x23 .x19 0#12)) = some (q8 s) :=
    (ld_ok (q7 s) _ _ _ _ v4 (by rw [sx0, x19_7, BitVec.add_zero])).trans (by rw [q8_eq])
  have s9 : ordinaryStep (q8 s) (.base (.LD .x24 .x19 8#12)) = some (q9 s) :=
    (ld_ok (q8 s) _ _ _ _ v5 (by rw [sx8, x19_8])).trans (by rw [q9_eq])
  have s10 : ordinaryStep (q9 s) (.base (.BEQ .x20 .x0 36#13)) = some (q10 s) := by
    rw [q10_eq]
    change some (execInstrBr (q9 s) (.BEQ .x20 .x0 36#13)) = some (execInstrBr (q9 s) _)
    rfl
  have pre := Steps.step f1 s1 (.step f2 s2 (.step f3 s3 (.step f4 s4 (.step f5 s5
    (.step f6 s6 (.step f7 s7 (.step f8 s8 (.step f9 s9 (.step f10 s10 (.refl _))))))))))
  by_cases ho : oo s = 0#64
  · refine ⟨_, _, q10 s, pre, q10_taken s ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q10_reg]; exact q9_x19
    · rw [q10_reg]; exact q9_x20
    · rw [q10_reg]; exact q9_x21
    · rw [q10_reg]; exact q9_x22
    · rw [q10_reg, q9_x23, if_pos ho]
    · rw [q10_reg, q9_x24, if_pos ho]
    · intro i h6 h7 h8 h19 h20 h21 h22 h23 h24
      exact q10_other i h6 h7 h8 h19 h20 h21 h22 h23 h24
    · intro p; exact q10_mem' s p
  · have pf := q10_fall s ho
    have h11 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q10 s)
        (pcT10 _ _ pf))
    have f11 : fetch im (q10 s) = some (.base (.SUB .x6 .x0 .x20)) := by
      rw [h11]; try rfl
    have p11 : (q11 s).pc = s.pc + 44#64 :=
      (q11_pc s).trans (pc_add4 _ _ 40 44 pf rfl)
    have p12 : (q12 s).pc = s.pc + 48#64 :=
      (q12_pc s).trans (pc_add4 _ _ 44 48 p11 rfl)
    have p13 : (q13 s).pc = s.pc + 52#64 :=
      (q13_pc s).trans (pc_add4 _ _ 48 52 p12 rfl)
    have p14 : (q14 s).pc = s.pc + 56#64 :=
      (q14_pc s).trans (pc_add4 _ _ 52 56 p13 rfl)
    have p15 : (q15 s).pc = s.pc + 60#64 :=
      (q15_pc s).trans (pc_add4 _ _ 56 60 p14 rfl)
    have p16 : (q16 s).pc = s.pc + 64#64 :=
      (q16_pc s).trans (pc_add4 _ _ 60 64 p15 rfl)
    have p17 : (q17 s).pc = s.pc + 68#64 :=
      (q17_pc s).trans (pc_add4 _ _ 64 68 p16 rfl)
    have x19_11 := q11_x19 (s := s)
    have h12 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q11 s)
        (pcT11 _ _ p11))
    have f12 : fetch im (q11 s) = some (.base (.LD .x7 .x19 16#12)) := by
      rw [h12]; try rfl
    have h13 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q12 s)
        (pcT12 _ _ p12))
    have f13 : fetch im (q12 s) = some (.base (.SRL .x23 .x23 .x20)) := by
      rw [h13]; try rfl
    have h14 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q13 s)
        (pcT13 _ _ p13))
    have f14 : fetch im (q13 s) = some (.base (.SLL .x8 .x24 .x6)) := by
      rw [h14]; try rfl
    have h15 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q14 s)
        (pcT14 _ _ p14))
    have f15 : fetch im (q14 s) = some (.base (.OR .x23 .x23 .x8)) := by
      rw [h15]; try rfl
    have h16 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q15 s) (pcT15 _ _ p15))
    have f16 : fetch im (q15 s) = some (.base (.SRL .x24 .x24 .x20)) := by
      rw [h16]; try rfl
    have h17 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q16 s) (pcT16 _ _ p16))
    have f17 : fetch im (q16 s) = some (.base (.SLL .x7 .x7 .x6)) := by
      rw [h17]; try rfl
    have h18 := (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q17 s) (pcT17 _ _ p17))
    have f18 : fetch im (q17 s) = some (.base (.OR .x24 .x24 .x7)) := by
      rw [h18]; try rfl
    have s11 : ordinaryStep (q10 s) (.base (.SUB .x6 .x0 .x20)) = some (q11 s) := by
      rw [q11_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s12 : ordinaryStep (q11 s) (.base (.LD .x7 .x19 16#12)) = some (q12 s) :=
      (ld_ok (q11 s) _ _ _ _ (v6 ho) (by rw [sx16, x19_11])).trans (by rw [q12_eq])
    have s13 : ordinaryStep (q12 s) (.base (.SRL .x23 .x23 .x20)) = some (q13 s) := by
      rw [q13_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s14 : ordinaryStep (q13 s) (.base (.SLL .x8 .x24 .x6)) = some (q14 s) := by
      rw [q14_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s15 : ordinaryStep (q14 s) (.base (.OR .x23 .x23 .x8)) = some (q15 s) := by
      rw [q15_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s16 : ordinaryStep (q15 s) (.base (.SRL .x24 .x24 .x20)) = some (q16 s) := by
      rw [q16_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s17 : ordinaryStep (q16 s) (.base (.SLL .x7 .x7 .x6)) = some (q17 s) := by
      rw [q17_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s18 : ordinaryStep (q17 s) (.base (.OR .x24 .x24 .x7)) = some (q18 s) := by
      rw [q18_eq]; first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have post := Steps.step f11 s11 (.step f12 s12 (.step f13 s13 (.step f14 s14
      (.step f15 s15 (.step f16 s16 (.step f17 s17 (.step f18 s18 (.refl _))))))))
    refine ⟨_, _, q18 s, Steps.trans pre post, ?_, q18_x19, q18_x20, q18_x21, q18_x22, ?_, ?_,
      ?_, q18_mem s⟩
    · exact q18_pc_fall s pf
    · rw [if_neg ho]; exact q18_x23
    · rw [if_neg ho]; exact q18_x24
    · intro i h6 h7 h8 h19 h20 h21 h22 h23 h24
      exact q18_other i h6 h7 h8 h19 h20 h21 h22 h23 h24

#print axioms extract_run
end Alias29.U2752.ExtractRun
