import LeafTreeTrace

/-! Statement and proofs; built by the lead before landing.

Every address below 0x2000, from 0x6210 up to 0x80000, or from 0xff6000 up lies outside every region written by the HT3 group loop. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

theorem outside_caller {q : Word}
    (h : q.toNat < 0x2000 ∨ (0x6210 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xff6000 ≤ q.toNat) :
    OutsideGroups .sign 0 q := by
  unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop LeafMark.Outside
  exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega, by omega⟩

#print axioms outside_caller
end Alias29.U2752.LeafAll
