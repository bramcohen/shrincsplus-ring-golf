import LeafTreeTrace

/-! Statement and proofs; built by the lead before landing.

The failure-log count word at 0x58200 lies outside every region written by the HT3 group loop. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

theorem outside_log : OutsideGroups .sign 0 (0x58200#64) := by
  unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop LeafMark.Outside
  exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, fun _ => by decide⟩, by decide⟩, by decide, by decide⟩

#print axioms outside_log
end Alias29.U2752.LeafAll
