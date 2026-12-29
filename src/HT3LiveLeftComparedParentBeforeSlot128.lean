import HT3LiveLeftComparedParent128
import HT3LiveLeftComparedSlot128

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128 on a live heap, the parent frame ends before the hash slot. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.parent_before_slot128 {m : Mode} {u w x f : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (a : Waiting128 u) (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → w.getMem q = f.getMem q) :
    (TopHash.parent w).toNat + 64 ≤ (TopHash.slot w).toNat := by
  rw [c.parent128 heap mem, c.hash_slot128 a]
  decide +kernel

#print axioms LeftCompared.parent_before_slot128
end Alias29.U2752.HT3.Launch.Group
