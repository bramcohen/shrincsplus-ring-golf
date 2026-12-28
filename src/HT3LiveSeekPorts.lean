import TopSeekCode
import TopHashCode

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the scratch registers keeps the hash ports. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.hash_ports (k : Kept s t) (p : TopHash.Ports s) : TopHash.Ports t :=
  ⟨(k.regs _ (by decide)).trans p.mode,(k.regs _ (by decide)).trans p.src,
    (k.regs _ (by decide)).trans p.bytes,(k.regs _ (by decide)).trans p.dst,
    (k.regs _ (by decide)).trans p.radix⟩

#print axioms Kept.hash_ports
end Alias29.U2752.TopSeek
