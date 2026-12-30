import HT3Frames2752
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

The seek dispatch keeps the heap frames installed by the HT3 frame writer. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Heap.kept {p : Word} {s t v : MachineState} (e : Exit p s t) (k : TopSeek.Kept t v) :
    Heap 823 s v := by
  refine ⟨?_, ?_⟩
  · intro a outside
    rw [MachineState.getMem, k.mem]
    exact e.heap.outside a outside
  · intro i lo hi off bound
    rw [MachineState.getMem, k.mem]
    exact e.heap.fieldAt i lo hi off bound

#print axioms Heap.kept
end Alias29.U2752.HT3.Frames
