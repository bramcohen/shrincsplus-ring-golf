import LeafTreeTrace

/-! Statement and proofs; built by the lead before landing.

The seed words 16 and 24 lie outside every region written by the HT3 group loop. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

theorem outside_seed {x : Word} (hx : x = 16 ∨ x = 24) : OutsideGroups .sign 0 x := by
  rcases hx with rfl | rfl <;>
  · unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop
      LeafMark.Outside
    exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, fun _ => ⟨by decide, by decide⟩⟩, by decide⟩,
      by decide, by decide⟩

#print axioms outside_seed
end Alias29.U2752.LeafAll
