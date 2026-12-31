import KeygenHandoffLiveInstalledHeap
import HT3LiveCompared256ParentBeforeSlot

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the compare at frame 256, the parent frame ends before the hash slot. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.compared256_parent_before_slot {sk : SecretKey} {h : Hash} {s z y t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (b : Group.Compared256 .keygen h s z y t k) :
    (TopHash.parent t).toNat + 64 ≤ (TopHash.slot t).toNat := by
  obtain ⟨x,f,heap,mem⟩ := a.live_installed_heap b.live
  exact b.parent_before_slot heap mem

#print axioms Handoff0.compared256_parent_before_slot
end Alias29.U2752.KeygenPath
