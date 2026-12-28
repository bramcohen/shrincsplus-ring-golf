import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry preserves every register outside the clobbered set of the hash code. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.preserved_regs {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p) :
    RegsPreserved TopHash.clobber s u := by
  obtain ⟨t,data,pos,e⟩ := h
  exact data.regs.trans (e.kept (c := TopHash.clobber) (fun _ h => h) (by decide))

#print axioms Saved.preserved_regs
end Alias29.U2752.TopHash
