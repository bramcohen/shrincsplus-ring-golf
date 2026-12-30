import HT3LiveSeekParentSpan
import HT3LiveSeekSlotSpan
import HT3LiveSeekNodeBefore
import HT3LiveSeekParentBefore

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the machine memory and the frame register keeps the space available for storing a fresh list entry. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_space (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (room : TopHash.Space s) : TopHash.Space t :=
  ⟨by rw [pos]; exact room.nodeFrame, k.tip_parent_span pos room.parentFrame,
    k.tip_slot_span pos room.dest, k.tip_node_before pos room.nodeBefore,
    k.tip_parent_before pos room.parentBefore⟩

#print axioms Kept.tip_space
end Alias29.U2752.TopSeek
