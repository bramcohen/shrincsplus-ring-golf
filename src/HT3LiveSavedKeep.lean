import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry keeps every word outside the packet area and outside the 32-byte record at the slot of
the earlier state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.keep_outside {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p)
    (q : Word) (outside : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (away : q.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat + 32 ≤ q.toNat) :
    u.getMem q = s.getMem q := by
  obtain ⟨t,data,pos,e⟩ := h
  exact (e.mem q (by rw [pos]; exact away)).trans (data.mem q outside)

#print axioms Saved.keep_outside
end Alias29.U2752.TopHash
