import LowerLeafStore

/-! Statement and proofs; built by the lead before landing.

The last slot of a chain, at round k at most the number of rounds, precedes the first slot of the next chain. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

theorem slot_before_next_chain (l : Layer) {d k : Nat} (hk : k ≤ rounds l) :
    slot l d k < slot l (d+1) 0 := by
  cases l <;> simp only [slot, rounds, width] at hk ⊢ <;> omega

#print axioms slot_before_next_chain
end Alias29.U2752.LowerLeaf
