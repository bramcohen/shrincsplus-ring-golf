import LowerLeafStore
import LowerLeafRanges

/-! Statement and proofs; built by the lead before landing.

A word at an offset of at most 16 inside the mark at a slot below 1134 of the mark buffer of a layer
is carried over by a buffer transfer: both bounds of the buffer hold at the final slot. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

variable {l : Layer} {s t : MachineState} {i : Nat}

theorem All.Buffer.mark_word (b : All.Buffer l s t) (hi : i < 1134) (p : Word)
    (hp : p.toNat ≤ 16) : t.getMem (markAddr l i + p) = s.getMem (markAddr l i + p) := by
  have n := mark_nat l hi p hp
  apply b
  · rw [n]
    unfold bufferBase buf
    omega
  · rw [n]
    unfold bufferBase buf
    omega

#print axioms All.Buffer.mark_word
end Alias29.U2752.LowerLeaf
