import LeafAllLogOutside
import LeafTreeRun
import SignLogRun2752

/-! Statement and proofs; built by the lead before landing.

The leaf subroutine keeps the failure-log count word. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

theorem Returned.log {h : Hash} {seed : BitVec 128} {v t : MachineState}
    (q : Returned .sign h seed v t) :
    t.getMem SignerLog.Log.LOG = v.getMem SignerLog.Log.LOG :=
  q.frame SignerLog.Log.LOG outside_log

#print axioms Returned.log
end Alias29.U2752.LeafAll
