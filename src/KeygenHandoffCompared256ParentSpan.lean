import KeygenHandoffLiveInstalledHeap
import HT3LiveCompared256ParentSpan

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the compare at frame 256, the parent frame is a 64 byte span. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.compared256_parent_span {sk : SecretKey} {h : Hash} {s z y t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (b : Group.Compared256 .keygen h s z y t k) :
    TopHash.Span (TopHash.parent t) 64 := by
  obtain ⟨x,f,heap,mem⟩ := a.live_installed_heap b.live
  exact b.parent_span256 heap mem

#print axioms Handoff0.compared256_parent_span
end Alias29.U2752.KeygenPath
