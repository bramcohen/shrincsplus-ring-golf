import SignPathStrip

/-! Statement and proofs; built by the lead before landing.

Verifier repeat `j` of a lower layer is the physical sibling of level `j + 1`. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Lower (Layer Pairs)
set_option autoImplicit false

theorem lower_sibling_level (p : Place) (l : Layer) (ps : Pairs) (s : MachineState) {j : Nat}
    (hj : j < count (profile p) l) :
    lowerNode p l ps s (count (profile p) l - 1 - j) =
      words s (Lower.sibling l (row p l) (j+1) ps) := by
  unfold lowerNode
  have e : count (profile p) l - (count (profile p) l - 1 - j + 1) + 1 = j + 1 := by omega
  rw [e]

#print axioms lower_sibling_level
end Alias29.U2752.Signer.Scan.PathWire
