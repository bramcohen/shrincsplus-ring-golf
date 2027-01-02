import SignRingRun2752

/-! A run changes only aligned doublewords within the machine's memory.
This covers the other keys in the interpreter's total memory function. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

variable {x : Word} {s t : MachineState} {q : Hash} {n : Nat}

/-- The key is not the address of a machine doubleword. -/
def OutsideMemory (x : Word) := x.toNat%8 ≠ 0 ∨ 2^24 ≤ x.toNat

private theorem OutsideMemory.aligned (bad : OutsideMemory x) {p : Word}
    (lim : p.toNat < 2^24) : x ≠ alignToDword p := by
  intro e
  unfold OutsideMemory at bad
  rw [e,alignToDword_toNat] at bad
  omega

private theorem hash_keeps (bad : OutsideMemory x) (arg : hashArgumentsValid s = true)
    (a : BitVec 256) : (writeHash s a).getMem x = s.getMem x := by
  simp only [hashArgumentsValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,
    decide_eq_true_eq] at arg
  have bound := of_decide_eq_true arg.2
  have eq (z : Word) (bound : z.toNat+8 < 2^64) : (z+8).toNat = z.toNat+8 := by
    rw [BitVec.toNat_add,show (8:Word).toNat = 8 from rfl,Nat.mod_eq_of_lt bound]
  have a1 := eq (s.getReg .x12) (by omega)
  have a2 := eq (s.getReg .x12 + 8) (by omega)
  have a3 := eq (s.getReg .x12 + 8 + 8) (by omega)
  unfold OutsideMemory at bad
  simp only [writeHash,MachineState.getMem_setPC,MachineState.writeWords]
  repeat' rw [MachineState.getMem_setMem_ne (by rw [Ne,← BitVec.toNat_inj]; omega)]

private theorem base_keeps (bad : OutsideMemory x) (i : Instr)
    (plain : ∀ csr rs1, i ≠ .CSRS csr rs1) (arg : memoryArgumentsValid s i = true) :
    (execInstrBr s i).getMem x = s.getMem x := by
  cases i <;> simp only [execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]
  all_goals try (split <;> rfl)
  case CSRS => exact False.elim (plain _ _ rfl)
  all_goals
    simp only [memoryArgumentsValid,memAccess,accessValid,rangeValid,MEMORY_BYTES,
      Bool.and_eq_true,decide_eq_true_eq] at arg
    have bound := of_decide_eq_true arg.1
  case SD =>
    apply MachineState.getMem_setMem_ne
    unfold OutsideMemory at bad
    rw [Ne,← BitVec.toNat_inj]
    omega
  all_goals
    simp only [MachineState.setWord32,MachineState.setHalfword,MachineState.setByte]
    exact MachineState.getMem_setMem_ne (bad.aligned (by omega))

private theorem ordinary_keeps (bad : OutsideMemory x) {i : Instruction}
    (step : ordinaryStep s i = some t) : t.getMem x = s.getMem x := by
  cases i with
  | base instr =>
    suffices v : memoryArgumentsValid s instr = true ∧ execInstrBr s instr = t by
      rw [← v.2]
      exact base_keeps bad instr (by intro c r e; rw [e] at step; contradiction) v.1
    have guarded {p : Bool} {u : MachineState}
        (v : (if p then some u else none) = some t) : p = true ∧ u = t := by
      cases p <;> simp_all
    cases instr <;> simp only [ordinaryStep,reduceCtorEq] at step <;> exact guarded step
  | _ =>
    simp only [ordinaryStep,Option.some.injEq] at step
    rw [← step,MachineState.getMem_setPC,MachineState.getMem_setReg]

theorem Run.outside (run : Run q s t n) (bad : OutsideMemory x) : t.getMem x = s.getMem x := by
  induction run with
  | steps st =>
    induction st with
    | refl => rfl
    | step _ one _ ih => exact ih.trans (ordinary_keeps bad one)
  | hash _ _ arg _ => exact hash_keeps bad arg _
  | trans _ _ ih jh => exact jh.trans ih

end Alias29.U2752.Signer.Scan.RingRows
