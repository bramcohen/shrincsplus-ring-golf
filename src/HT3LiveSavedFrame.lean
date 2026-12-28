import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry keeps the frame register of the earlier state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.frame_reg {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p) :
    u.getReg .x4 = s.getReg .x4 := by
  obtain ⟨t,out,_,e⟩ := h
  exact (e.kept .x4 (by decide)).trans (out.regs .x4 (by decide))

#print axioms Saved.frame_reg
end Alias29.U2752.TopHash
