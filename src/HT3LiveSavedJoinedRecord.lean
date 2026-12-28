import HT3LaunchEmptyRead2752
import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

A saved hash entry leaves a joined record of the answer at the slot of the earlier state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.joined_record {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p) :
    HT3.Launch.JoinedRecord u (TopHash.slot s) l r a p := by
  obtain ⟨t,data,pos,e⟩ := h
  rw [← pos]
  exact ⟨e.lo,e.hi,e.left,e.right,e.label,e.twin⟩

#print axioms Saved.joined_record
end Alias29.U2752.TopHash
