import LowerLeafLoop

/-! Statement and proofs; built by the lead before landing.

A mark of the lower buffer, with an offset of at most 16 bytes, lies above the end window 0x6210 of every chain, so it is away from the end of any chain index. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

theorem mark_away_end (l : Layer) {i d : Nat} (hi : i < 1134) (p : Word) (hp : p.toNat ≤ 16) :
    awayEnd d (markAddr l i + p) := by
  right
  rw [mark_nat l hi p hp]
  have := (buf_range l).1
  omega

#print axioms mark_away_end
end Alias29.U2752.LowerLeaf
