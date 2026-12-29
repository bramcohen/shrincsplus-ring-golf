import HT3LiveCompared256Parent
import HT3LiveCompared256Slot

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256 on a live heap, the parent frame ends before the hash slot. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.parent_before_slot {m : Mode} {h : Hash} {s z y t x f : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → t.getMem q = f.getMem q) :
    (TopHash.parent t).toNat + 64 ≤ (TopHash.slot t).toNat := by
  rw [b.parent256 heap mem, b.hash_slot]
  decide +kernel

#print axioms Compared256.parent_before_slot
end Alias29.U2752.HT3.Launch.Group
