import SignLoopTermination
import IssuedPaths

/-! §3.7. Local RV64 instruction checks for the signing counters.
The branch order follows Alias29RetryCount and Alias29Hot.step20.
The actual image, program counters, scratch register, immediates and
branch targets must satisfy the checks below. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

def regs : Registers := ⟨.x18, .x19, .x20⟩

/-- Check a decoded instruction at one address. Fetch depends only on PC. -/
def At (im : Image) (pc : Word) (i : Instr) :=
  fetch im (initialMachine.setPC pc) = some (.base i)

variable {im : Image} {pc back dest : Word} {s : MachineState} {n k slots : Nat}
  {tmp : Reg}

theorem At.fetch_at {i : Instr} (op : At im pc i) (here : s.pc = pc) :
    fetch im s = some (.base i) := by
  rw [fetch, here]
  exact op

/-- The index test is common to a skip and a retry with slots left. -/
structure Index (im : Image) (pc back : Word) : Prop where
  inc : At im pc (.ADDI .x18 .x18 1)
  branch : ∃ off, At im (pc+4) (.BLTU .x18 .x19 off) ∧ pc+4+signExtend13 off = back

structure Indexed (s t : MachineState) (n : Nat) (back : Word) : Prop where
  target : t.pc = if n = 0 then s.pc+8 else back
  index : t.getReg .x18 = s.getReg .x18 + 1
  exactIndex : (t.getReg .x18).toNat = (s.getReg .x18).toNat + 1
  mem : t.mem = s.mem
  keep : ∀ r, r ≠ .x18 → t.getReg r = s.getReg r

private theorem inc_exact (x : Word) (fits : x.toNat + 1 < 2^64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt fits]

theorem Index.run (code : Index im pc back) (here : s.pc = pc)
    (live : (s.getReg .x18).toNat + (n+1) = (s.getReg .x19).toNat) :
    ∃ t, Steps im s 2 2 t ∧ Indexed s t n back := by
  obtain ⟨off, branch, dst⟩ := code.branch
  let v := execInstrBr s (.ADDI .x18 .x18 1)
  let t := execInstrBr v (.BLTU .x18 .x19 off)
  have hpc : v.pc = pc+4 := congrArg (· + 4) here
  have run : Steps im s 2 2 t :=
    .step (code.inc.fetch_at here) rfl (.step (branch.fetch_at hpc) rfl (.refl _))
  have fits := (s.getReg .x19).isLt
  have inc := inc_exact (s.getReg .x18) (by omega)
  have flag : BitVec.ult (v.getReg .x18) (v.getReg .x19) = true ↔ n ≠ 0 := by
    change BitVec.ult (s.getReg .x18 + 1) (s.getReg .x19) = true ↔ _
    rw [BitVec.ult, decide_eq_true_eq, inc]
    omega
  have next : t = v.setPC (if n = 0 then s.pc+8 else back) := by
    change (if BitVec.ult (v.getReg .x18) (v.getReg .x19) then
      v.setPC (v.pc + signExtend13 off) else v.setPC (v.pc + 4)) = _
    rw [hpc, dst, here, show pc+4+4 = pc+8 by rw [BitVec.add_assoc]; rfl]
    by_cases e : n = 0 <;> simp [flag, e]
  refine ⟨t, run, ?_⟩
  rw [next]
  exact ⟨rfl, rfl, inc, rfl, fun r hr => MachineState.getReg_setReg_ne _ _ _ _ hr.symm⟩

/-- Rejection is tested first on a retry. The threshold encoded by
ADDI is one less than the number of available slots. -/
structure Slot (im : Image) (pc dest : Word) (tmp : Reg) (slots : Nat) : Prop where
  fresh : tmp ≠ .x0 ∧ tmp ≠ .x18 ∧ tmp ≠ .x19 ∧ tmp ≠ .x20
  inc : At im pc (.ADDI .x20 .x20 1)
  limit : ∃ imm, At im (pc+4) (.ADDI tmp .x0 imm) ∧ (signExtend12 imm).toNat + 1 = slots
  branch : ∃ off, At im (pc+8) (.BLTU tmp .x20 off) ∧ pc+8+signExtend13 off = dest

structure Counted (s t : MachineState) (k : Nat) (dest : Word) (tmp : Reg) : Prop where
  target : t.pc = if k = 0 then dest else s.pc+12
  used : t.getReg .x20 = s.getReg .x20 + 1
  exactUsed : (t.getReg .x20).toNat = (s.getReg .x20).toNat + 1
  mem : t.mem = s.mem
  keep : ∀ r, r ≠ .x20 → r ≠ tmp → t.getReg r = s.getReg r

theorem Slot.run (code : Slot im pc dest tmp slots) (here : s.pc = pc)
    (fits : slots < 2^64) (live : (s.getReg .x20).toNat + (k+1) = slots) :
    ∃ t, Steps im s 3 3 t ∧ Counted s t k dest tmp := by
  obtain ⟨imm, limit, size⟩ := code.limit
  obtain ⟨off, branch, dst⟩ := code.branch
  let v := execInstrBr s (.ADDI .x20 .x20 1)
  let w := execInstrBr v (.ADDI tmp .x0 imm)
  let t := execInstrBr w (.BLTU tmp .x20 off)
  have hpc : v.pc = pc+4 := congrArg (· + 4) here
  have wpc : w.pc = pc+8 := by
    change v.pc+4 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have run : Steps im s 3 3 t :=
    .step (code.inc.fetch_at here) rfl (.step (limit.fetch_at hpc) rfl
      (.step (branch.fetch_at wpc) rfl (.refl _)))
  have val : w.getReg tmp = signExtend12 imm := by
    change (v.setReg tmp (0#64 + signExtend12 imm)).getReg tmp = _
    rw [MachineState.getReg_setReg_eq code.fresh.1, BitVec.zero_add]
  have keep (r : Reg) (hr : r ≠ tmp) : w.getReg r = v.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  have used : w.getReg .x20 = s.getReg .x20 + 1 := keep _ code.fresh.2.2.2.symm
  have inc := inc_exact (s.getReg .x20) (by omega)
  have flag : BitVec.ult (w.getReg tmp) (w.getReg .x20) = true ↔ k = 0 := by
    rw [val, used, BitVec.ult, decide_eq_true_eq, inc]
    omega
  have next : t = w.setPC (if k = 0 then dest else s.pc+12) := by
    change (if BitVec.ult (w.getReg tmp) (w.getReg .x20) then
      w.setPC (w.pc + signExtend13 off) else w.setPC (w.pc + 4)) = _
    rw [wpc, dst, here, show pc+8+4 = pc+12 by rw [BitVec.add_assoc]; rfl]
    by_cases e : k = 0 <;> simp [flag, e]
  refine ⟨t, run, ?_⟩
  rw [next]
  refine ⟨rfl, used, ?_, ?_, fun r h j => (keep r j).trans ?_⟩
  · change (w.getReg .x20).toNat = _
    rw [used, inc]
  · change (v.setReg tmp _).mem = _
    cases tmp <;> rfl
  · exact MachineState.getReg_setReg_ne _ _ _ _ h.symm

#print axioms Index.run
#print axioms Slot.run
end Alias29.U2752.SignLoop.Counter
