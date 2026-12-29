import HT3LaunchAppend2752
import HT3LiveExitRegs

/-! Statement and proofs; built by the lead before landing.

A completed scan append leaves the stack pointer where the offer started, whatever the scan count. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {u v y : MachineState} {s : MachineState} {w : List Word}
  {j : Nat} {a d : Word} {n : Nat}

theorem Appended.stack (b : Appended m h s u v y w j a d n) : y.getReg .x2 = u.getReg .x2 :=
  (b.twins.live_regs .x2 (by decide)).trans (b.offer.regs .x2 (by decide))

#print axioms Appended.stack
end Alias29.U2752.HT3.Launch.Group
