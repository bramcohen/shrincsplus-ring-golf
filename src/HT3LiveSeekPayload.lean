import HT3LiveSeekTriple

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the machine memory and the frame register keeps every word of the triple buffer of
the tip. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_payload_read (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4) (off : Word) :
    t.getMem (TopHash.triple t + off) = s.getMem (TopHash.triple s + off) := by
  rw [k.tip_triple_eq pos]
  exact congrFun k.mem _

#print axioms Kept.tip_payload_read
end Alias29.U2752.TopSeek
