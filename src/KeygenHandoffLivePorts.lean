import KeygenHandoffInitial
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

After a live heap update, the hash ports are as at the h-free keygen handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.live_ports {sk : SecretKey} {s u : MachineState} {writes : List Word}
    (a : Handoff0 sk s) (live : LiveHeap s u writes) : TopHash.Ports u := by
  have p := a.initial.1.control.ports
  exact ⟨(live.regs _ (by decide)).trans p.mode, (live.regs _ (by decide)).trans p.src,
    (live.regs _ (by decide)).trans p.bytes, (live.regs _ (by decide)).trans p.dst,
    (live.regs _ (by decide)).trans p.radix⟩

#print axioms Handoff0.live_ports
end Alias29.U2752.KeygenPath
