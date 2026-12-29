import KeygenHandoffLiveInstalledHeap
import HT3LiveLeftComparedParent128

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the compare of the left partner at frame 128 on a live heap, the parent word is the frame 64 address. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.left_compared_parent128 {sk : SecretKey} {s u w : MachineState} {d r : Word}
    (a : Handoff0 sk s) (c : Group.LeftCompared .keygen u w 128 d r)
    (live : LiveHeap s w Group.refilledWrites) :
    TopHash.parent w = HT3.Frames.addr 64 := by
  obtain ⟨x,f,heap,mem⟩ := a.live_installed_heap live
  exact c.parent128 heap mem

#print axioms Handoff0.left_compared_parent128
end Alias29.U2752.KeygenPath
