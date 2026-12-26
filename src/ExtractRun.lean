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
   shl 19 19 3, addi 19 19 80, ld 23 19 0, ld 24 19 8] ++
  skip 0 20 0 [sub 6 0 20, ld 7 19 16, lsr 23 23 20, lsl 8 24 6, bor 23 23 8,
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

def aW (s : MachineState) : Word := s.getMem (s.getReg .x12 + 8#64)
def aA (s : MachineState) : Word := ((aW s >>> 6) <<< 3) + 80#64

theorem ld_ok (t : MachineState) (rd rs : Reg) (off : BitVec 12) (a : Word)
    (h : accessValid a 8 = true) (ha : t.getReg rs + signExtend12 off = a) :
    ordinaryStep t (.base (.LD rd rs off)) = some (execInstrBr t (.LD rd rs off)) := by
  apply if_pos
  rw [ha]
  exact h

def exRegs : List Reg := [.x6, .x7, .x8, .x19, .x20, .x21, .x22, .x23, .x24]

theorem mem_q18 (s : MachineState) (p : Word) : (q18 s).getMem p = s.getMem p := by
  simp only [q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1,
    execInstrBr]
  split_ifs <;> simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]

def oo (s : MachineState) : Word := aW s &&& 63#64

theorem hx0 (t : MachineState) : t.getReg .x0 = 0#64 := rfl

local macro "qs" : tactic =>
  `(tactic| simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
    MachineState.getMem_setPC, MachineState.getMem_setReg, hx0,
    MachineState.getReg_setReg_eq (r := .x6) (by decide),
    MachineState.getReg_setReg_eq (r := .x7) (by decide),
    MachineState.getReg_setReg_eq (r := .x8) (by decide),
    MachineState.getReg_setReg_eq (r := .x19) (by decide),
    MachineState.getReg_setReg_eq (r := .x20) (by decide),
    MachineState.getReg_setReg_eq (r := .x21) (by decide),
    MachineState.getReg_setReg_eq (r := .x22) (by decide),
    MachineState.getReg_setReg_eq (r := .x23) (by decide),
    MachineState.getReg_setReg_eq (r := .x24) (by decide),
    sx8, sx16, sx24, sx0, sx63, sx80, aA, aW, oo, BitVec.add_zero, add_zero])

set_option hygiene false in
local macro "qsn" : tactic =>
  `(tactic| simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
    MachineState.getMem_setPC, MachineState.getMem_setReg, hx0,
    MachineState.getReg_setReg_eq (r := .x6) (by decide),
    MachineState.getReg_setReg_eq (r := .x7) (by decide),
    MachineState.getReg_setReg_eq (r := .x8) (by decide),
    MachineState.getReg_setReg_eq (r := .x19) (by decide),
    MachineState.getReg_setReg_eq (r := .x20) (by decide),
    MachineState.getReg_setReg_eq (r := .x21) (by decide),
    MachineState.getReg_setReg_eq (r := .x22) (by decide),
    MachineState.getReg_setReg_eq (r := .x23) (by decide),
    MachineState.getReg_setReg_eq (r := .x24) (by decide),
    n6, n7, n8, n19, n20, n21, n22, n23, n24, sx8, sx16, sx24, sx0, sx63, sx80, aA, aW, oo, BitVec.add_zero, add_zero])

theorem q9_pc (s : MachineState) :
    (q9 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := rfl

theorem q9_x19 : (q9 s).getReg .x19 = aA s := by qs
theorem q9_x20 : (q9 s).getReg .x20 = oo s := by qs
theorem q9_x21 : (q9 s).getReg .x21 = s.getMem (s.getReg .x12 + 16#64) := by qs
theorem q9_x22 : (q9 s).getReg .x22 = s.getMem (s.getReg .x12 + 24#64) := by qs
theorem q9_x23 : (q9 s).getReg .x23 = s.getMem (aA s) := by qs
theorem q9_x24 : (q9 s).getReg .x24 = s.getMem (aA s + 8#64) := by qs

theorem q10_reg (t : MachineState) (i : Reg) : (q10 t).getReg i = (q9 t).getReg i := by
  unfold q10; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]

theorem q10_mem (t : MachineState) (p : Word) : (q10 t).getMem p = (q9 t).getMem p := by
  unfold q10; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]

theorem q10_taken (t : MachineState) (h : oo t = 0#64) : (q10 t).pc = t.pc + 72#64 := by
  have hb : ((q9 t).getReg .x20 == (q9 t).getReg .x0) = true := by
    rw [q9_x20, hx0, h]; simp
  have sx : signExtend13 36#13 = 36#64 := by decide
  unfold q10
  rw [execInstrBr, if_pos hb, ← sx, show (q9 t).pc = t.pc + 36#64 from q9_pc t]
  simp only [BitVec.add_assoc]
  rfl

theorem q10_fall (t : MachineState) (h : oo t ≠ 0#64) : (q10 t).pc = t.pc + 40#64 := by
  have hb : ¬ ((q9 t).getReg .x20 == (q9 t).getReg .x0) = true := by
    rw [q9_x20, hx0]; simpa using h
  unfold q10
  rw [execInstrBr, if_neg hb, show (q9 t).pc = t.pc + 36#64 from q9_pc t]
  simp only [BitVec.add_assoc]
  rfl

theorem q18_pc (s : MachineState) : (q18 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64
    + 4#64 + 4#64 + 4#64 := rfl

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
  have x12_1 : (q1 s).getReg .x12 = s.getReg .x12 := by qs
  have x12_2 : (q2 s).getReg .x12 = s.getReg .x12 := by qs
  have x19_7 : (q7 s).getReg .x19 = aA s := by qs
  have x19_8 : (q8 s).getReg .x19 = aA s := by qs
  have f1 : fetch im s = some (.base (.LD .x19 .x12 8#12)) := (hc.fetch s rfl).trans rfl
  have f2 : fetch im (q1 s) = some (.base (.LD .x21 .x12 16#12)) :=
    (hc.tail.fetch (q1 s) rfl).trans rfl
  have f3 : fetch im (q2 s) = some (.base (.LD .x22 .x12 24#12)) :=
    (hc.tail.tail.fetch (q2 s) rfl).trans rfl
  have f4 : fetch im (q3 s) = some (.base (.ANDI .x20 .x19 63#12)) :=
    (hc.tail.tail.tail.fetch (q3 s) rfl).trans rfl
  have f5 : fetch im (q4 s) = some (.base (.SRLI .x19 .x19 6#6)) :=
    (hc.tail.tail.tail.tail.fetch (q4 s) rfl).trans rfl
  have f6 : fetch im (q5 s) = some (.base (.SLLI .x19 .x19 3#6)) :=
    (hc.tail.tail.tail.tail.tail.fetch (q5 s) rfl).trans rfl
  have f7 : fetch im (q6 s) = some (.base (.ADDI .x19 .x19 80#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.fetch (q6 s) rfl).trans rfl
  have f8 : fetch im (q7 s) = some (.base (.LD .x23 .x19 0#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.fetch (q7 s) rfl).trans rfl
  have f9 : fetch im (q8 s) = some (.base (.LD .x24 .x19 8#12)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q8 s) rfl).trans rfl
  have f10 : fetch im (q9 s) = some (.base (.BEQ .x20 .x0 36#13)) :=
    (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q9 s) rfl).trans rfl
  have s1 : ordinaryStep s (.base (.LD .x19 .x12 8#12)) = some (q1 s) :=
    ld_ok s _ _ _ _ v1 (by rw [sx8])
  have s2 : ordinaryStep (q1 s) (.base (.LD .x21 .x12 16#12)) = some (q2 s) :=
    ld_ok (q1 s) _ _ _ _ v2 (by rw [sx16, x12_1])
  have s3 : ordinaryStep (q2 s) (.base (.LD .x22 .x12 24#12)) = some (q3 s) :=
    ld_ok (q2 s) _ _ _ _ v3 (by rw [sx24, x12_2])
  have s4 : ordinaryStep (q3 s) (.base (.ANDI .x20 .x19 63#12)) = some (q4 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s5 : ordinaryStep (q4 s) (.base (.SRLI .x19 .x19 6#6)) = some (q5 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s6 : ordinaryStep (q5 s) (.base (.SLLI .x19 .x19 3#6)) = some (q6 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s7 : ordinaryStep (q6 s) (.base (.ADDI .x19 .x19 80#12)) = some (q7 s) := by
    first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s8 : ordinaryStep (q7 s) (.base (.LD .x23 .x19 0#12)) = some (q8 s) :=
    ld_ok (q7 s) _ _ _ _ v4 (by rw [sx0, x19_7, BitVec.add_zero])
  have s9 : ordinaryStep (q8 s) (.base (.LD .x24 .x19 8#12)) = some (q9 s) :=
    ld_ok (q8 s) _ _ _ _ v5 (by rw [sx8, x19_8])
  have s10 : ordinaryStep (q9 s) (.base (.BEQ .x20 .x0 36#13)) = some (q10 s) := by
    change some (execInstrBr (q9 s) (.BEQ .x20 .x0 36#13)) = some (q10 s)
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
      have n6 := Ne.symm h6
      have n7 := Ne.symm h7
      have n8 := Ne.symm h8
      have n19 := Ne.symm h19
      have n20 := Ne.symm h20
      have n21 := Ne.symm h21
      have n22 := Ne.symm h22
      have n23 := Ne.symm h23
      have n24 := Ne.symm h24
      rw [q10_reg]
      qsn
    · intro p; rw [q10_mem]; qs
  · have x19_11 : (q11 s).getReg .x19 = aA s := by qs
    have x19_12 : (q12 s).getReg .x19 = aA s := by qs
    have f11 : fetch im (q10 s) = some (.base (.SUB .x6 .x0 .x20)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q10 s)
        (by rw [q10_fall s ho]; bv_omega)).trans rfl
    have f12 : fetch im (q11 s) = some (.base (.LD .x7 .x19 16#12)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q11 s)
        (by rw [show (q11 s).pc = (q10 s).pc + 4#64 from rfl, q10_fall s ho]; bv_omega)).trans rfl
    have f13 : fetch im (q12 s) = some (.base (.SRL .x23 .x23 .x20)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q12 s)
        (by rw [show (q12 s).pc = (q10 s).pc + 4#64 + 4#64 from rfl, q10_fall s ho]; bv_omega)).trans rfl
    have f14 : fetch im (q13 s) = some (.base (.SLL .x8 .x24 .x6)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q13 s)
        (by rw [show (q13 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 from rfl, q10_fall s ho]
            bv_omega)).trans rfl
    have f15 : fetch im (q14 s) = some (.base (.OR .x23 .x23 .x8)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch (q14 s)
        (by rw [show (q14 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 from rfl,
              q10_fall s ho]
            bv_omega)).trans rfl
    have f16 : fetch im (q15 s) = some (.base (.SRL .x24 .x24 .x20)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q15 s)
        (by rw [show (q15 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 from rfl,
              q10_fall s ho]
            bv_omega)).trans rfl
    have f17 : fetch im (q16 s) = some (.base (.SLL .x7 .x7 .x6)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q16 s)
        (by rw [show (q16 s).pc = (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 from rfl,
              q10_fall s ho]
            bv_omega)).trans rfl
    have f18 : fetch im (q17 s) = some (.base (.OR .x24 .x24 .x7)) :=
      (hc.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.fetch
        (q17 s)
        (by rw [show (q17 s).pc =
              (q10 s).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 from rfl,
              q10_fall s ho]
            bv_omega)).trans rfl
    have s11 : ordinaryStep (q10 s) (.base (.SUB .x6 .x0 .x20)) = some (q11 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s12 : ordinaryStep (q11 s) (.base (.LD .x7 .x19 16#12)) = some (q12 s) :=
      ld_ok (q11 s) _ _ _ _ (v6 ho) (by rw [sx16, x19_11])
    have s13 : ordinaryStep (q12 s) (.base (.SRL .x23 .x23 .x20)) = some (q13 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s14 : ordinaryStep (q13 s) (.base (.SLL .x8 .x24 .x6)) = some (q14 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s15 : ordinaryStep (q14 s) (.base (.OR .x23 .x23 .x8)) = some (q15 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s16 : ordinaryStep (q15 s) (.base (.SRL .x24 .x24 .x20)) = some (q16 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s17 : ordinaryStep (q16 s) (.base (.SLL .x7 .x7 .x6)) = some (q17 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have s18 : ordinaryStep (q17 s) (.base (.OR .x24 .x24 .x7)) = some (q18 s) := by
      first
        | rfl
        | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
        | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
    have post := Steps.step f11 s11 (.step f12 s12 (.step f13 s13 (.step f14 s14
      (.step f15 s15 (.step f16 s16 (.step f17 s17 (.step f18 s18 (.refl _))))))))
    refine ⟨_, _, q18 s, Steps.trans pre post, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q18_pc, q10_fall s ho]; bv_omega
    · qs
    · qs
    · qs
    · qs
    · rw [if_neg ho]; qs
    · rw [if_neg ho]; qs
    · intro i h6 h7 h8 h19 h20 h21 h22 h23 h24
      have n6 := Ne.symm h6
      have n7 := Ne.symm h7
      have n8 := Ne.symm h8
      have n19 := Ne.symm h19
      have n20 := Ne.symm h20
      have n21 := Ne.symm h21
      have n22 := Ne.symm h22
      have n23 := Ne.symm h23
      have n24 := Ne.symm h24
      qsn
    · intro p; exact mem_q18 s p

#print axioms extract_run
end Alias29.U2752.ExtractRun
