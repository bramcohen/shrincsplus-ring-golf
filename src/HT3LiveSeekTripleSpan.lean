import HT3LiveSeekTriple

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the machine memory and the frame register keeps the 72-byte span of the triple
buffer of the tip. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_nodes_span (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (nodes : TopHash.Span (TopHash.triple s) 72) : TopHash.Span (TopHash.triple t) 72 := by
  rw [k.tip_triple_eq pos]
  exact nodes

#print axioms Kept.tip_nodes_span
end Alias29.U2752.TopSeek
