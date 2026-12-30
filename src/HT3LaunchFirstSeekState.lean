import HT3FirstSeekFrame
import HT3ParentStack
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The caller state of the launch survives the first record and the first parent. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerState.firstSeek {entry t u w : MachineState} {a : BitVec 256}
    (state : CallerState entry t) (store : FirstEntry.Stored t u a)
    (above : FirstEntry.AboveRecord t u) (below : FirstEntry.BelowHeap t u)
    (parent : FirstEntry.Parent u w) : CallerState entry w :=
  state.move (FirstEntry.Parent.stack_start store parent) (CallerFrame.firstSeek above below parent)

#print axioms CallerState.firstSeek
end Alias29.U2752.HT3.Launch
