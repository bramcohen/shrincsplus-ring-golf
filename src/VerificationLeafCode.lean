import VerificationLeafPacket

/-! The conditional second call. The first ECALL writes its four
words in place. Read the layer bit of mask 6. BEQ jumps over all remaining
instructions on HT0 and HT3. On HT1 and HT2 the repeat stub edits
only the header and final two words before calling HASH again. -/

namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000

-- ADDI, SRL, ANDI.
def selectBit : List (BitVec 32) := [0x00600313, 0x00835333, 0x00137313]

-- LD, SLLI, SRLI, ADDI twice, SD three times.
def edit : List (BitVec 32) := [0x00053383, 0x01839393, 0x0183d393,
  0x40038393, 0x40038393, 0x00753023, 0x02053823, 0x02053c23]

def code : List (BitVec 32) := [0x73] ++ selectBit ++ [0x02030463] ++ edit ++ [0x73]

abbrev choose.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .and (.bin .srl (.c 6#64) (.reg .x8)) (.c 1#64)) }, [], []⟩, (.c 0x100c#64), .endOfCode, 3, 3⟩
theorem choose : (symRun {} selectBit 0x1000#64 4) = some choose.res := by rfl
abbrev fixup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x10))
  let e1 : E := (.bin .sll e0 (.c 24#64))
  let e2 : E := (.bin .srl e1 (.c 24#64))
  let e3 : E := (.bin .add e2 (.c 0x800#64))
  ⟨⟨{ RegFile.init with r7 := e3 }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 0#64⟩, e3)], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1020#64), .endOfCode, 8, 8⟩
theorem fixup : (symRun {} edit 0x1000#64 9) = some fixup.res := by rfl

theorem counts : code.length = 14 ∧ choose.res.steps = 3 ∧ choose.res.cycles = 3 ∧
    fixup.res.steps = 8 ∧ fixup.res.cycles = 8 := ⟨rfl,rfl,rfl,rfl,rfl⟩

def selected (s : MachineState) (base : Word) :=
  choose.res.st.toState s (base + 16#64)

def branched (s : MachineState) (base : Word) (i : Fin 4) :=
  (selected s base).setPC (if candidate.doubled i then base + 20#64 else base + 56#64)

def edited (s : MachineState) (base : Word) :=
  fixup.res.st.toState s (base + 52#64)

variable {im : Image} {s : MachineState} {base : Word} {i : Fin 4}

theorem selected_bit (layer : s.getReg .x8 = BitVec.ofNat 64 i.val) :
    (selected s base).getReg .x6 = if candidate.doubled i then 1#64 else 0#64 := by
  simp only [selected, SymState.toState_getReg, choose.res, RegFile.get, E.eval, BinOp.eval, layer]
  fin_cases i <;> rfl

theorem branch (hc : CodeAt im base code) (pc : s.pc = base + 4#64)
    (layer : s.getReg .x8 = BitVec.ofNat 64 i.val) :
    Steps im s 4 4 (branched s base i) := by
  have pre : CodeAt im (base + 4#64) selectBit := CodeAt.sub hc 1 3 (by decide)
  have run := symRun_reloc choose rfl pre s pc True.intro
  rw [show choose.res.pc.eval s = 4108#64 by rfl,
      bv_reloc_off base 4#64 4108#64 16#64 (by decide)] at run
  have op : fetch im (selected s base) = some (.base (.BEQ .x6 .x0 40#13)) :=
    (CodeAt.fetch_at hc 4 0x02030463 rfl _ rfl).trans rfl
  have step : ordinaryStep (selected s base) (.base (.BEQ .x6 .x0 40#13)) =
      some (branched s base i) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, selected_bit layer,
      branched, show (selected s base).pc = base + 16#64 by rfl,
      show (selected s base).getReg .x0 = 0 by rfl, BitVec.add_assoc]
    cases candidate.doubled i <;> rfl
  exact run.trans (show Steps im (selected s base) 1 1 (branched s base i) from
    .step op step (.refl _))

theorem branch_regs (s : MachineState) (base : Word) (i : Fin 4) :
    RegsPreserved [.x6,.x7] s (branched s base i) := by
  intro r h
  rw [branched, MachineState.getReg_setPC]
  exact SymState.regsPreserved (st := choose.res.st) (by decide) s _ r h

theorem branch_mem (s : MachineState) (base : Word) (i : Fin 4) (w : Word) :
    (branched s base i).getMem w = s.getMem w := by
  rw [branched, MachineState.getMem_setPC, selected, SymState.memEq_of_nil rfl]

theorem edit_steps (hc : CodeAt im base code) (pc : s.pc = base + 20#64)
    (src : s.getReg .x10 = 4096#64) :
    Steps im s 8 8 (edited s base) := by
  have mid : CodeAt im (base + 20#64) edit := CodeAt.sub hc 5 8 (by decide)
  have ok : fixup.res.obligs s := by
    simp only [Result.obligs, fixup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, src]
    decide
  have run := symRun_reloc fixup rfl mid s pc ok
  rw [show fixup.res.pc.eval s = 4128#64 by rfl,
      bv_reloc_off base 20#64 4128#64 52#64 (by decide)] at run
  exact run

#print axioms branch
#print axioms edit_steps
end Alias29.U2752.LeafDispatch
