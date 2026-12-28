import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A later state that preserves memory below a valid slot destination except the frame address has the kept
words of a live heap whose write list gains that frame address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_heap_keep {s u y : MachineState} {w : List Word} {a : Word} {j : Nat}
    (live : LiveHeap s u w) (slot : slotOK a)
    (keep : ∀ q : Word, 0x2060 ≤ q.toNat → q.toNat < a.toNat → q ≠ addr j → y.getMem q = u.getMem q) :
    ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 → q ∉ addr j :: w → y.getMem q = s.getMem q := by
  intro q lo hi out
  have nm := List.mem_cons.not.mp out
  rw [not_or] at nm
  have low := slot.1
  exact (keep q (by omega) (by omega) nm.1).trans (live.keep q lo hi nm.2)

#print axioms tip_heap_keep
end Alias29.U2752.HT3.Launch.Group
