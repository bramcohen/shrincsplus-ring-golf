import Top2752ScanJoinBatch

/-! Statement and proofs; built by the lead before landing.

A join batch leaves the stack pointer unchanged. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_stack {b : Word} {T : Leaves} {j : Nat} {s t : MachineState} {H' : Heap}
    {cost : ExecCost} (jo : JoinBatchOut b T j s t H' cost) : t.getReg .x2 = s.getReg .x2 :=
  jo.regs .x2 (by decide)

#print axioms join_stack
end Alias29.U2752.Top.Mem
