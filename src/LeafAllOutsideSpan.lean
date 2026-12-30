import LeafTreeTrace

/-! Statement and proofs; built by the lead before landing.

The boot span of the packer's inputs, from 0x70678 to 0x710e0, lies outside every region written by the HT3 group loop. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

theorem outside_span {q : Word} (lo : 0x70678 ≤ q.toNat) (hi : q.toNat < 0x710e0) :
    OutsideGroups .sign 0 q := by
  unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop LeafMark.Outside
  exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega, by omega⟩

#print axioms outside_span
end Alias29.U2752.LeafAll
