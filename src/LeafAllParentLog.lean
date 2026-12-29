import LeafAllLogBelow
import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf return, the record store and the first parent the failure log word still holds its starting value. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (Frames)
set_option autoImplicit false

theorem parent_log {h : Hash} {seed : BitVec 128} {s v t u w : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (parent : HT3.FirstEntry.Parent u w) :
    w.getMem SignerLog.Log.LOG = s.getMem SignerLog.Log.LOG :=
  (parent.keep SignerLog.Log.LOG
    (by first | decide | (unfold SignerLog.Log.LOG; decide) | decide +kernel)
    (by first | decide | (unfold SignerLog.Log.LOG; decide) | decide +kernel)).trans
    (log_below l a b)

#print axioms parent_log
end Alias29.U2752.LeafAll
