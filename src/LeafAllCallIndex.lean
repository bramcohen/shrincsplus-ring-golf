import LeafTreeRun
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

After the control area call and the sign-mode leaf subroutine, the control word 0xb2008 holds the caller's tree index. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_index {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (call : TopCall.Leaves 0x5808 s v) (q : Returned .sign h seed v t) :
    t.getMem 0xb2008 = s.getReg .x11 :=
  q.saved.2.trans call.index

#print axioms call_index
end Alias29.U2752.LeafAll
