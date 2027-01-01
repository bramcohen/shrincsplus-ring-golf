import LeafTreeRun
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

After the control area call at 0x5808 and the leaf subroutine, the sign-mode return lands at 0x5818. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem returned_pc {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (call : TopCall.Leaves 0x5808 s v) (q : Returned .sign h seed v t) : t.pc = 0x5818 := by
  rw [q.pc, call.ra]
  rfl

#print axioms returned_pc
end Alias29.U2752.LeafAll
