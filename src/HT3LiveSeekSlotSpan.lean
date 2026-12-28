import HT3LiveSeekSlot

/-! Statement and proofs; built by the lead before landing.

A state that keeps the machine after the seek step and keeps the frame register has a hash slot span of 32
bytes whenever the earlier state has one. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.tip_slot_span {s t : MachineState} (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (span : TopHash.Span (TopHash.slot s) 32) : TopHash.Span (TopHash.slot t) 32 := by
  rw [k.tip_slot_eq pos]
  exact span

#print axioms Kept.tip_slot_span
end Alias29.U2752.TopSeek
