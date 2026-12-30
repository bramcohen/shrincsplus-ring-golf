import LeafAllLogBelow
import HT3CallerFrameLog

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf return, a step that keeps the words below the heap and any later caller frame the failure log count word still holds its starting value. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem caller_log {h : Hash} {seed : BitVec 128} {s v t u w : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (frame : HT3.Launch.CallerFrame u w) :
    w.getMem SignerLog.Log.LOG = s.getMem SignerLog.Log.LOG := by
  first
    | exact (frame.log).trans (log_below l a b)
    | (have f := frame.log; have g := log_below l a b; unfold SignerLog.Log.LOG at g ⊢; exact f.trans g)

#print axioms caller_log
end Alias29.U2752.LeafAll
