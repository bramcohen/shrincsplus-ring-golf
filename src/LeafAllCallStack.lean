import LeafTreeRun
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

After the control area call and the sign-mode leaf subroutine, the stack pointer is unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_stack {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (call : TopCall.Leaves 0x5808 s v) (q : Returned .sign h seed v t) :
    t.getReg .x2 = s.getReg .x2 :=
  q.stack.trans (call.regs .x2 (by decide))

#print axioms call_stack
end Alias29.U2752.LeafAll
