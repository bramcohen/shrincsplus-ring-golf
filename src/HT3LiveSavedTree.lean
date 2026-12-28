import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry in a valid space keeps the tree word at address 0x2008. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.tree_eq {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p)
    (room : TopHash.Space s) : u.getMem 0x2008 = s.getMem 0x2008 := by
  obtain ⟨t,out,same,e⟩ := h
  exact (e.mem 0x2008 (.inl (by rw [same]; exact lt_of_lt_of_le (by decide) room.dest.lo))).trans out.tree

#print axioms Saved.tree_eq
end Alias29.U2752.TopHash
