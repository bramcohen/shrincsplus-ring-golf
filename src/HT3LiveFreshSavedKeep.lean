import HT3LiveSavedKeep
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

A saved hash entry after a seek step that kept the memory keeps every word outside the packet area and
outside the 32-byte record at the slot of the later state. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {t : MachineState}

theorem Saved.keep_after_seek {v u : MachineState} {a : BitVec 256} {l r : Word} {p : Nat} {d : Word}
    (kept : TopSeek.Kept v t) (h : TopHash.Saved t u a l r p) (slot : TopHash.slot t = d)
    (q : Word) (outside : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (away : q.toNat < d.toNat ∨ d.toNat + 32 ≤ q.toNat) : u.getMem q = v.getMem q := by
  rw [← slot] at away
  exact (h.keep_outside q outside away).trans (congrFun kept.mem q)

#print axioms Saved.keep_after_seek
end Alias29.U2752.TopHash
