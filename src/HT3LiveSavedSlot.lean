import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

After a saved hash entry the slot register holds the slot of the earlier state, for any children and
modulus. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.slot_reg {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p) :
    u.getReg .x8 = TopHash.slot s := by
  obtain ⟨w,parsed,same,entry⟩ := h
  exact entry.out.trans same

#print axioms Saved.slot_reg
end Alias29.U2752.TopHash
