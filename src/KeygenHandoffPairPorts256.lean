import KeygenHandoffInitial
import HT3LaunchPartner2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, a state that keeps the persistent registers of the handoff after the first pair
has the hash ports. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_ports256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (safe : HT3.Launch.PairKept s w) : TopHash.Ports w := by
  have p := a.initial.1.control.ports
  exact ⟨(safe.regs _ (by decide)).trans p.mode,(safe.regs _ (by decide)).trans p.src,
    (safe.regs _ (by decide)).trans p.bytes,(safe.regs _ (by decide)).trans p.dst,
    (safe.regs _ (by decide)).trans p.radix⟩

#print axioms Handoff0.pair_ports256
end Alias29.U2752.KeygenPath
