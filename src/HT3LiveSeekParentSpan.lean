import HT3LiveSeekParent

/-! Statement and proofs; built by the lead before landing.

A kept search state with the same frame register has a parent span of 64 bytes whenever the earlier state
has one. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.tip_parent_span {s t : MachineState} (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (span : TopHash.Span (TopHash.parent s) 64) : TopHash.Span (TopHash.parent t) 64 := by
  rw [k.tip_parent_eq pos]
  exact span

#print axioms Kept.tip_parent_span
end Alias29.U2752.TopSeek
