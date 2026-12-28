import HT3LiveHashStart
import TopHashEntry

/-! Statement and proofs; built by the lead before landing.

After a saved hash entry with the frame above the packet area, the scan register holds the start word of
the earlier state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s u : MachineState}

theorem Saved.cursor_reg {a : BitVec 256} {l r : Word} {p : Nat} (h : TopHash.Saved s u a l r p)
    (low : 0x2060 ≤ (s.getReg .x4).toNat) : u.getReg .x16 = TopHash.start s := by
  obtain ⟨t,data,_,entry⟩ := h
  exact entry.scan.trans (data.toFrame.start_eq low)

#print axioms Saved.cursor_reg
end Alias29.U2752.TopHash
