import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent keeps the stack pointer of the stored record's starting state. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.stack_start {s u w : MachineState} {a : BitVec 256}
    (record : Stored s u a) (parent : Parent u w) : w.getReg .x2 = s.getReg .x2 :=
  parent.stack.trans record.stack

#print axioms Parent.stack_start
end Alias29.U2752.HT3.FirstEntry
