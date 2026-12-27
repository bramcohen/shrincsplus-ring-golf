import SignRevealedChainInputs

/-! Statement and proofs; built by the lead before landing.

The hypotheses of `revealed_plain` and `revealed_tip`, the first plain field of the verifier layer
`L` and the count of its plain marks plus nine, are satisfied by exactly one verifier layer for each
lower tree: the layers 1 to 3 of the verifier are the trees `ht0` to `ht2`, and the cases of `Layer` run from `ht2` down to `ht0`. So the two theorems are
not vacuous. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
set_option autoImplicit false

theorem revealed_hyps (l : Layer) :
    ∃ L : Fin 4, Verifier.Plain.first L = fieldOf l ∧
      (CountScreen.layer L.val).plain + 9 = count l := by
  cases l
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

#print axioms revealed_hyps
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
