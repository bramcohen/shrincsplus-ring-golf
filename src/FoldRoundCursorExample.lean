import FoldRoundExample
import FoldRoundCursor

/-! §3.4. Exercise the same two HT3 steps as FoldRoundExample with
one copy of the round and a two-halfword row. The front BEQ skips
the loop if empty. Otherwise LHU reads the header pointer for slot 7,
then the back BNE returns to LHU for slot 9. -/

namespace Alias29.U2752.FoldRound.CursorExample
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Example (plan node)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def image : Image :=
  ⟨Cursor.init ++ [0x04880c63, 0xffe85503] ++ body (some 0x3900) ++
    [0xfa8818e3, 0x00100293, 0x73], []⟩

def entry := (Example.entry.setReg .x8 0x3900).setMem 0x3900 0x38003890

theorem initial : Ready plan 40 42 entry := by
  constructor
  · exact ⟨node 1 2, ⟨⟨by decide, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro j lo hi
    interval_cases j <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem initAt : CodeAt image 0x1000 Cursor.init := by apply CodeAt.of_take <;> decide +kernel

/-- No memory precondition, even on the row. -/
theorem empty (s : MachineState) (hp : s.pc = 0x1000) (zero : s.getReg .x16 = 0) :
    Steps image s 3 3 ((Cursor.started s).setPC 0x1060) := by
  have first := Cursor.steps (s := s) (by rw [hp]; exact initAt)
  have op : fetch image (Cursor.started s) = some (.base (.BEQ .x16 .x8 88#13)) := by
    rw [fetch, Cursor.pc, hp]
    rfl
  have cnt : (Cursor.started s).getReg .x16 = (Cursor.started s).getReg .x8 := by
    rw [Cursor.count (n:=0) zero, Cursor.regs _ (by decide), BitVec.add_zero]
  refine first.trans (Steps.step op ?_ (Steps.refl _))
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, Cursor.pc, hp,
    cnt, beq_self_eq_true]
  rfl

def gate (st : Nat) : Word := if st = 40 then 0x1008 else 0x105c

def site : Caller image plan 40 2 2 2 3 (· = entry) (fun _ => False) (some 0x3900) where
  phase j s := s.pc = gate j ∧ s.getReg .x8 = 0x3900 ∧ s.getMem 0x3900 = 0x38003890
  setup s hs := by
    subst s
    obtain ⟨run, ok⟩ := Cursor.setup initAt initial
    exact .steps run (.next ⟨ok, rfl, rfl, rfl⟩)
  select j s hs phase := by
    obtain ⟨x,hx⟩ := hs.state
    let op := if j.val = 0 then Instr.BEQ .x16 .x8 88 else Instr.BNE .x16 .x8 8112
    let z := s.setPC 0x100c
    let ptr := slot (plan.index (40+j.val)) 8
    let u := (s.setReg .x10 ptr).setPC 0x1010
    have test : fetch image s = some (.base op) := by
      rw [fetch, phase.1]
      fin_cases j <;> rfl
    have skip : Steps image s 1 1 z := by
      fin_cases j <;> refine Steps.step test ?_ (.refl _)
      all_goals
        simp only [ordinaryStep, op, memoryArgumentsValid, memAccess, execInstrBr,
          if_true, Nat.reduceEqDiff, if_false, hx.count, phase.1, phase.2.1]
        rfl
    have fetchLoad : fetch image z = some (.base (.LHU .x10 .x16 4094#12)) := by
      rw [fetch, show z.pc = 0x100c by rfl]
      rfl
    let a := z.getReg .x16 + signExtend12 4094#12
    have valid : accessValid a 2 = true := by
      unfold a z
      rw [MachineState.getReg_setPC, hx.count]
      fin_cases j <;> rfl
    have read : (z.getHalfword a).zeroExtend 64 = ptr := by
      unfold a z
      rw [MachineState.getReg_setPC, hx.count]
      fin_cases j
      · change (extractHalfword (s.getMem 0x3900) 1).zeroExtend 64 = _
        rw [phase.2.2]
        rfl
      · change (extractHalfword (s.getMem 0x3900) 0).zeroExtend 64 = _
        rw [phase.2.2]
        rfl
    have load : Steps image z 1 1 u := by
      refine Steps.step fetchLoad ?_ (.refl _)
      unfold a at valid read
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, valid, read, if_true,
        show z.pc = 0x100c by rfl]
      rfl
    refine .steps (skip.trans load) (.next ⟨⟨?_, rfl, ?_, ?_⟩, ?_⟩)
    · change CodeAt image 0x1010 (body (some 0x3900))
      apply CodeAt.of_take <;> decide +kernel
    · intro r hr
      have ne : Reg.x10 ≠ r := by rintro rfl; exact (by decide : Reg.x10 ∉ carried) hr
      exact MachineState.getReg_setReg_ne _ _ _ _ ne
    · exact fun _ _ _ _ _ => rfl
    · intro v y out
      refine ⟨?_, ?_, ?_⟩
      · rw [out.pc]
        fin_cases j <;> rfl
      · rw [out.regs _ (by decide)]
        exact phase.2.1
      · rw [out.mem _ (by unfold scratch; fin_cases j <;> decide +kernel)]
        exact phase.2.2
  finish s hs phase := by
    obtain ⟨x,hx⟩ := hs.state
    have test : fetch image s = some (.base (.BNE .x16 .x8 8112#13)) := by
      rw [fetch, phase.1]
      rfl
    have exit : Steps image s 1 1 (s.setPC 0x1060) := by
      refine Steps.step test ?_ (.refl _)
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hx.count,
        phase.1, phase.2.1, if_true]
      rfl
    let z := s.setPC 0x1060
    let t := execInstrBr z (.ADDI .x5 .x0 1)
    have halt : fetch image z = some (.base (.ADDI .x5 .x0 1)) := by
      rw [fetch, show z.pc = 0x1060 by rfl]
      rfl
    have mode : Steps image z 1 1 t := .step halt rfl (.refl _)
    have op : fetch image t = some (.base .ECALL) := by
      rw [fetch, show t.pc = 0x1064 by rfl]
      rfl
    exact .steps (exit.trans mode) (.stop op rfl)

/-- Two setup cycles, two rounds at 23 each, one branch to the exit
and two cycles to halt. -/
theorem path : Segment image (fun _ => False) entry 2 51 := by
  exact (chain Example.fits (by decide) site).run entry rfl

#print axioms initial
#print axioms initAt
#print axioms empty
#print axioms site
#print axioms path
end Alias29.U2752.FoldRound.CursorExample
