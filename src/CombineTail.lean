import ExtractRun

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the tail of the image's `combine` (VerifierImageCode 130-139),
unpack step 4a: the four doubleword stores of the record and the two pointer increments,
executed instruction by instruction.
Statement first: `tail_run`: from `CodeAt im s.pc tailCode` (6 words: `sd x23,0(x13);
sd x24,8(x13); sd x25,16(x13); sd x22,24(x13); addi x12,x12,32; addi x13,x13,32`) and the
accessibility of the four stores (`x13`, `x13+8`, `x13+16`, `x13+24`, width 8), some
`Steps im s k c u` with `u.pc = s.pc + 24`, `x12` and `x13` increased by 32, the four words
`x23 x24 x25 x22` of `s` stored at `x13`, `x13+8`, `x13+16`, `x13+24`, every other stored word
and every other register unchanged. `tailCode_image`: it is the last six words of
`Verifier.combine`. The hypotheses are jointly satisfiable: any `x13` whose four words are
writable. -/

namespace Alias29.U2752.CombineTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem Alias29.U2752.ImageUnpack Alias29.U2752.DivideMem
open Alias29.U2752.DivideBody Alias29.U2752.DivideRun Alias29.U2752.ExtractRun
set_option autoImplicit false
set_option maxRecDepth 8000

open Alias29.U2752.Verifier in
def tailCode : List (BitVec 32) :=
  [sd 23 13 0, sd 24 13 8, sd 25 13 16, sd 22 13 24, addi 12 12 32, addi 13 13 32]

theorem tailCode_image : Alias29.U2752.Verifier.combine.drop 22 = tailCode := by rfl

theorem sx32 : signExtend12 32#12 = 32#64 := by decide

variable {im : Image} {s : MachineState}

def c1 (s : MachineState) := execInstrBr s (.SD .x13 .x23 0#12)
def c2 (s : MachineState) := execInstrBr (c1 s) (.SD .x13 .x24 8#12)
def c3 (s : MachineState) := execInstrBr (c2 s) (.SD .x13 .x25 16#12)
def c4 (s : MachineState) := execInstrBr (c3 s) (.SD .x13 .x22 24#12)
def c5 (s : MachineState) := execInstrBr (c4 s) (.ADDI .x12 .x12 32#12)
def c6 (s : MachineState) := execInstrBr (c5 s) (.ADDI .x13 .x13 32#12)

theorem c1_eq (s : MachineState) : c1 s = execInstrBr s (.SD .x13 .x23 0#12) := rfl
theorem c2_eq (s : MachineState) : c2 s = execInstrBr (c1 s) (.SD .x13 .x24 8#12) := rfl
theorem c3_eq (s : MachineState) : c3 s = execInstrBr (c2 s) (.SD .x13 .x25 16#12) := rfl
theorem c4_eq (s : MachineState) : c4 s = execInstrBr (c3 s) (.SD .x13 .x22 24#12) := rfl
theorem c5_eq (s : MachineState) : c5 s = execInstrBr (c4 s) (.ADDI .x12 .x12 32#12) := rfl
theorem c6_eq (s : MachineState) : c6 s = execInstrBr (c5 s) (.ADDI .x13 .x13 32#12) := rfl

attribute [irreducible] c1 c2 c3 c4 c5 c6

theorem ex_sd (t : MachineState) (a b : Reg) (off : BitVec 12) :
    execInstrBr t (.SD a b off) =
      (t.setMem (t.getReg a + signExtend12 off) (t.getReg b)).setPC (t.pc + 4) := rfl

theorem gm_reg (t : MachineState) (a v : Word) (r : Reg) :
    (t.setMem a v).getReg r = t.getReg r := by
  cases r <;> rfl

theorem sd_reg (t : MachineState) (a b i : Reg) (off : BitVec 12) :
    (execInstrBr t (.SD a b off)).getReg i = t.getReg i := by
  rw [ex_sd, MachineState.getReg_setPC, gm_reg]

theorem sd_pc (t : MachineState) (a b : Reg) (off : BitVec 12) :
    (execInstrBr t (.SD a b off)).pc = t.pc + 4 := by
  rw [ex_sd]; rfl

theorem sd_mem (t : MachineState) (a b : Reg) (off : BitVec 12) (p : Word) :
    (execInstrBr t (.SD a b off)).getMem p =
      if p = t.getReg a + signExtend12 off then t.getReg b else t.getMem p := by
  rw [ex_sd, MachineState.getMem_setPC]
  by_cases h : p = t.getReg a + signExtend12 off
  · rw [if_pos h, h]; exact MachineState.getMem_setMem_eq
  · rw [if_neg h]; exact MachineState.getMem_setMem_ne h

theorem sd_ok (t : MachineState) (a b : Reg) (off : BitVec 12) (addr : Word)
    (h : accessValid addr 8 = true) (ha : t.getReg a + signExtend12 off = addr) :
    ordinaryStep t (.base (.SD a b off)) = some (execInstrBr t (.SD a b off)) := by
  apply if_pos
  show accessValid (t.getReg a + signExtend12 off) 8 = true
  rw [ha]
  exact h

theorem c1_reg (i : Reg) : (c1 s).getReg i = s.getReg i := by rw [c1_eq, sd_reg]
theorem c2_reg (i : Reg) : (c2 s).getReg i = s.getReg i := by rw [c2_eq, sd_reg, c1_reg]
theorem c3_reg (i : Reg) : (c3 s).getReg i = s.getReg i := by rw [c3_eq, sd_reg, c2_reg]
theorem c4_reg (i : Reg) : (c4 s).getReg i = s.getReg i := by rw [c4_eq, sd_reg, c3_reg]

theorem c1_pc (s : MachineState) : (c1 s).pc = s.pc + 4 := by rw [c1_eq, sd_pc]
theorem c2_pc (s : MachineState) : (c2 s).pc = (c1 s).pc + 4 := by rw [c2_eq, sd_pc]
theorem c3_pc (s : MachineState) : (c3 s).pc = (c2 s).pc + 4 := by rw [c3_eq, sd_pc]
theorem c4_pc (s : MachineState) : (c4 s).pc = (c3 s).pc + 4 := by rw [c4_eq, sd_pc]
theorem c5_pc (s : MachineState) : (c5 s).pc = (c4 s).pc + 4 := by
  rw [c5_eq, ex_addi, gs_pc]
theorem c6_pc (s : MachineState) : (c6 s).pc = (c5 s).pc + 4 := by
  rw [c6_eq, ex_addi, gs_pc]

theorem c1_mem (p : Word) : (c1 s).getMem p =
    if p = s.getReg .x13 + 0#64 then s.getReg .x23 else s.getMem p := by
  rw [c1_eq, sd_mem, sx0]
theorem c2_mem (p : Word) : (c2 s).getMem p =
    if p = s.getReg .x13 + 8#64 then s.getReg .x24 else (c1 s).getMem p := by
  rw [c2_eq, sd_mem, sx8, c1_reg, c1_reg]
theorem c3_mem (p : Word) : (c3 s).getMem p =
    if p = s.getReg .x13 + 16#64 then s.getReg .x25 else (c2 s).getMem p := by
  rw [c3_eq, sd_mem, sx16, c2_reg, c2_reg]
theorem c4_mem (p : Word) : (c4 s).getMem p =
    if p = s.getReg .x13 + 24#64 then s.getReg .x22 else (c3 s).getMem p := by
  rw [c4_eq, sd_mem, sx24, c3_reg, c3_reg]

theorem c6_mem (p : Word) : (c6 s).getMem p = (c4 s).getMem p := by
  rw [c6_eq, ex_addi, gs_mem, c5_eq, ex_addi, gs_mem]

theorem nx12 : Reg.x12 ≠ Reg.x0 := by decide
theorem nx13 : Reg.x13 ≠ Reg.x0 := by decide
theorem n1312 : Reg.x13 ≠ Reg.x12 := by decide
theorem n1213 : Reg.x12 ≠ Reg.x13 := by decide

theorem addi_self (t : MachineState) (r : Reg) (imm : BitVec 12) (h : r ≠ .x0) :
    (execInstrBr t (.ADDI r r imm)).getReg r = t.getReg r + signExtend12 imm := by
  rw [ex_addi]; exact gs_eq _ _ _ _ h

theorem addi_other (t : MachineState) (r i : Reg) (imm : BitVec 12) (h : i ≠ r) :
    (execInstrBr t (.ADDI r r imm)).getReg i = t.getReg i := by
  rw [ex_addi]; exact gs_ne _ _ _ _ _ h

theorem c5_x12 : (c5 s).getReg .x12 = s.getReg .x12 + 32#64 := by
  rw [c5_eq, addi_self _ _ _ nx12, c4_reg, sx32]

theorem c5_x13 : (c5 s).getReg .x13 = s.getReg .x13 := by
  rw [c5_eq, addi_other _ _ _ _ n1312, c4_reg]

theorem c6_x13 : (c6 s).getReg .x13 = s.getReg .x13 + 32#64 := by
  rw [c6_eq, addi_self _ _ _ nx13, c5_x13, sx32]

theorem c6_x12 : (c6 s).getReg .x12 = s.getReg .x12 + 32#64 := by
  rw [c6_eq, addi_other _ _ _ _ n1213, c5_x12]

theorem c6_other (i : Reg) (h12 : i ≠ .x12) (h13 : i ≠ .x13) :
    (c6 s).getReg i = s.getReg i := by
  rw [c6_eq, addi_other _ _ _ _ h13, c5_eq, addi_other _ _ _ _ h12, c4_reg]

theorem pcF (t : MachineState) (b : Word) (h : t.pc = b + 4 + 4 + 4 + 4 + 4) :
    t.pc + 4 = b + 24#64 := by
  rw [h]; bv_omega

theorem ne8 (a : Word) : a ≠ a + 8#64 := by intro h; bv_omega
theorem ne16 (a : Word) : a ≠ a + 16#64 := by intro h; bv_omega
theorem ne24 (a : Word) : a ≠ a + 24#64 := by intro h; bv_omega
theorem n816 (a : Word) : a + 8#64 ≠ a + 16#64 := by intro h; bv_omega
theorem n824 (a : Word) : a + 8#64 ≠ a + 24#64 := by intro h; bv_omega
theorem n1624 (a : Word) : a + 16#64 ≠ a + 24#64 := by intro h; bv_omega

theorem tail_run (hc : CodeAt im s.pc tailCode)
    (v0 : accessValid (s.getReg .x13) 8 = true)
    (v1 : accessValid (s.getReg .x13 + 8#64) 8 = true)
    (v2 : accessValid (s.getReg .x13 + 16#64) 8 = true)
    (v3 : accessValid (s.getReg .x13 + 24#64) 8 = true) :
    ∃ k c u, Steps im s k c u ∧ u.pc = s.pc + 24#64 ∧
      u.getReg .x12 = s.getReg .x12 + 32#64 ∧ u.getReg .x13 = s.getReg .x13 + 32#64 ∧
      u.getMem (s.getReg .x13) = s.getReg .x23 ∧
      u.getMem (s.getReg .x13 + 8#64) = s.getReg .x24 ∧
      u.getMem (s.getReg .x13 + 16#64) = s.getReg .x25 ∧
      u.getMem (s.getReg .x13 + 24#64) = s.getReg .x22 ∧
      (∀ p, p ≠ s.getReg .x13 → p ≠ s.getReg .x13 + 8#64 → p ≠ s.getReg .x13 + 16#64 →
        p ≠ s.getReg .x13 + 24#64 → u.getMem p = s.getMem p) ∧
      (∀ i, i ≠ .x12 → i ≠ .x13 → u.getReg i = s.getReg i) := by
  have p1 : (c1 s).pc = s.pc + 4#64 := c1_pc s
  have p2 : (c2 s).pc = s.pc + 4#64 + 4#64 := (c2_pc s).trans (congrArg (· + 4#64) p1)
  have p3 : (c3 s).pc = s.pc + 4#64 + 4#64 + 4#64 := (c3_pc s).trans (congrArg (· + 4#64) p2)
  have p4 : (c4 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 :=
    (c4_pc s).trans (congrArg (· + 4#64) p3)
  have p5 : (c5 s).pc = s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 :=
    (c5_pc s).trans (congrArg (· + 4#64) p4)
  have h1 : fetch im s = decodeInstruction _ := hc.fetch s rfl
  have h2 := hc.tail.fetch (c1 s) p1
  have h3 := hc.tail.tail.fetch (c2 s) p2
  have h4 := hc.tail.tail.tail.fetch (c3 s) p3
  have h5 := hc.tail.tail.tail.tail.fetch (c4 s) p4
  have h6 := hc.tail.tail.tail.tail.tail.fetch (c5 s) p5
  have f1 : fetch im s = some (.base (.SD .x13 .x23 0#12)) := by rw [h1]; try rfl
  have f2 : fetch im (c1 s) = some (.base (.SD .x13 .x24 8#12)) := by rw [h2]; try rfl
  have f3 : fetch im (c2 s) = some (.base (.SD .x13 .x25 16#12)) := by rw [h3]; try rfl
  have f4 : fetch im (c3 s) = some (.base (.SD .x13 .x22 24#12)) := by rw [h4]; try rfl
  have f5 : fetch im (c4 s) = some (.base (.ADDI .x12 .x12 32#12)) := by rw [h5]; try rfl
  have f6 : fetch im (c5 s) = some (.base (.ADDI .x13 .x13 32#12)) := by rw [h6]; try rfl
  have s1 : ordinaryStep s (.base (.SD .x13 .x23 0#12)) = some (c1 s) :=
    (sd_ok s _ _ _ _ v0 (by rw [sx0, BitVec.add_zero])).trans (by rw [c1_eq])
  have s2 : ordinaryStep (c1 s) (.base (.SD .x13 .x24 8#12)) = some (c2 s) :=
    (sd_ok (c1 s) _ _ _ _ v1 (by rw [sx8, c1_reg])).trans (by rw [c2_eq])
  have s3 : ordinaryStep (c2 s) (.base (.SD .x13 .x25 16#12)) = some (c3 s) :=
    (sd_ok (c2 s) _ _ _ _ v2 (by rw [sx16, c2_reg])).trans (by rw [c3_eq])
  have s4 : ordinaryStep (c3 s) (.base (.SD .x13 .x22 24#12)) = some (c4 s) :=
    (sd_ok (c3 s) _ _ _ _ v3 (by rw [sx24, c3_reg])).trans (by rw [c4_eq])
  have s5 : ordinaryStep (c4 s) (.base (.ADDI .x12 .x12 32#12)) = some (c5 s) := by
    rw [c5_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have s6 : ordinaryStep (c5 s) (.base (.ADDI .x13 .x13 32#12)) = some (c6 s) := by
    rw [c6_eq]; first
      | rfl
      | (simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true]; rfl)
      | simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true]
  have post := Steps.step f1 s1 (.step f2 s2 (.step f3 s3 (.step f4 s4 (.step f5 s5
    (.step f6 s6 (.refl _))))))
  refine ⟨_, _, c6 s, post, ?_, c6_x12, c6_x13, ?_, ?_, ?_, ?_, ?_, c6_other⟩
  · exact (c6_pc s).trans (pcF _ _ p5)
  · rw [c6_mem, c4_mem, if_neg (ne24 _), c3_mem, if_neg (ne16 _), c2_mem, if_neg (ne8 _),
      c1_mem, if_pos (BitVec.add_zero _).symm]
  · rw [c6_mem, c4_mem, if_neg (n824 _), c3_mem, if_neg (n816 _), c2_mem, if_pos rfl]
  · rw [c6_mem, c4_mem, if_neg (n1624 _), c3_mem, if_pos rfl]
  · rw [c6_mem, c4_mem, if_pos rfl]
  · intro p h0 h8 h16 h24
    rw [c6_mem, c4_mem, if_neg h24, c3_mem, if_neg h16, c2_mem, if_neg h8, c1_mem,
      if_neg (by rw [BitVec.add_zero]; exact h0)]

end Alias29.U2752.CombineTail
