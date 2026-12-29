import KeygenHandoffLiveInstalledHeap
import HT3LiveHeap128Modulus

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the frame 128 modulus word of a live heap is the divisor for one. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.heap128_modulus {sk : SecretKey} {s t : MachineState}
    (a : Handoff0 sk s) (live : LiveHeap s t Group.refilledWrites) :
    TopSeek.word t (HT3.Frames.addr 128) 12 = Uniform2752.JoinLabel.divisor 1 := by
  obtain ⟨x,f,heap,mem⟩ := a.live_installed_heap live
  exact Group.Heap128.modulus heap mem

#print axioms Handoff0.heap128_modulus
end Alias29.U2752.KeygenPath
