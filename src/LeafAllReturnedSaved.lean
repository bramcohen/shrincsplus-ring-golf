import LeafTreeRun
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

After the leaf subroutine the control word 0xb2000 still holds the caller's link register. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem returned_saved {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (call : TopCall.Leaves 0x5808 s v) (q : Returned .sign h seed v t) :
    t.getMem 0xb2000 = s.getReg .x1 :=
  q.saved.1.trans call.saved

#print axioms returned_saved
end Alias29.U2752.LeafAll
