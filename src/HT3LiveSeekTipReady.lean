import HT3LiveSeekPorts
import HT3LiveSeekTripleSpan

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the scratch registers, the memory and the frame register keeps the readiness of the tip hash query. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_ready (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (ready : TopHash.TipReady s) : TopHash.TipReady t :=
  ⟨k.hash_ports ready.toPorts, by rw [pos]; exact ready.nodeFrame,
    k.tip_nodes_span pos ready.nodes⟩

#print axioms Kept.tip_ready
end Alias29.U2752.TopSeek
