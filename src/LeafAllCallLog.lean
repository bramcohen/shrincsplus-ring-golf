import LeafAllReturnedLog
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

The control area call and the sign-mode leaf subroutine together leave the failure log word unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_log {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t) :
    t.getMem SignerLog.Log.LOG = s.getMem SignerLog.Log.LOG :=
  a.log.trans (l.frame SignerLog.Log.LOG (by decide) (by decide))

#print axioms call_log
end Alias29.U2752.LeafAll
