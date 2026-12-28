import KeygenHandoffFourthPorts
import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the second pair state after the fourth seek has the hash ports. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false
open HT3.Launch

theorem Handoff0.second_pair_ports {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.Ports t := by
  have p := a.fourth_ports f
  exact ⟨(b.regs _ (by decide)).trans p.mode,(b.regs _ (by decide)).trans p.src,
    (b.regs _ (by decide)).trans p.bytes,(b.regs _ (by decide)).trans p.dst,
    (b.regs _ (by decide)).trans p.radix⟩

#print axioms Handoff0.second_pair_ports
end Alias29.U2752.KeygenPath
