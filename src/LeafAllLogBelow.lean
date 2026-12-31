import LeafAllCallLog
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf subroutine and any step that keeps the words below the heap, the failure log word still holds its starting value. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem log_below {h : Hash} {seed : BitVec 128} {s v t u : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) :
    u.getMem SignerLog.Log.LOG = s.getMem SignerLog.Log.LOG :=
  (b SignerLog.Log.LOG (.inr (by decide))).trans (call_log l a)

#print axioms log_below
end Alias29.U2752.LeafAll
