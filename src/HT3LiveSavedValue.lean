import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry stores, in the two doublewords of the slot, the value formed from the low 120 bits of the
answer and the reduced next 64 bits. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.value_eq {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p) :
    (u.getMem (TopHash.slot s)).toNat + 2^64 * (u.getMem (TopHash.slot s + 8)).toNat =
      a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120 := by
  obtain ⟨t,_,same,e⟩ := h
  have val := e.value
  rw [same] at val
  exact val

#print axioms Saved.value_eq
end Alias29.U2752.TopHash
