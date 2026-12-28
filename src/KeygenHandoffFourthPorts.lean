import KeygenHandoffInitial
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the fourth seek state has the hash ports. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false
open HT3.Launch

theorem Handoff0.fourth_ports {sk : SecretKey} {h : Hash} {s v : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) : TopHash.Ports v := by
  have p := a.initial.1.control.ports
  exact ⟨(f.regs _ (by decide)).trans p.mode,(f.regs _ (by decide)).trans p.src,
    (f.regs _ (by decide)).trans p.bytes,(f.regs _ (by decide)).trans p.dst,
    (f.regs _ (by decide)).trans p.radix⟩

#print axioms Handoff0.fourth_ports
end Alias29.U2752.KeygenPath
