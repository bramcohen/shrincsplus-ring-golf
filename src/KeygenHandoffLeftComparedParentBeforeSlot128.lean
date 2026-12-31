import KeygenHandoffLiveInstalledHeap
import HT3LiveLeftComparedParentBeforeSlot128

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the compare of the left partner at frame 128 on a live heap, the parent frame ends before the hash slot. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.left_compared_parent_before_slot128 {sk : SecretKey} {s u w : MachineState} {d r : Word}
    (a : Handoff0 sk s) (c : Group.LeftCompared .keygen u w 128 d r) (waiting : Group.Waiting128 u)
    (live : LiveHeap s w Group.refilledWrites) :
    (TopHash.parent w).toNat + 64 ≤ (TopHash.slot w).toNat := by
  obtain ⟨x,f,heap,mem⟩ := a.live_installed_heap live
  exact c.parent_before_slot128 waiting heap mem

#print axioms Handoff0.left_compared_parent_before_slot128
end Alias29.U2752.KeygenPath
