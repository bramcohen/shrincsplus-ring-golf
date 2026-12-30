import HT3LaunchThird2752

/-! Statement and proofs; built by the lead before landing.

After the insertion keep, the zeroing step and a kept step, the stack register is that of the starting state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem InsertKeep.third_stack {s t u v : MachineState} (b : InsertKeep s t)
    (a : TopSeek.AfterZero (Frames.addr 128) t u) (k : TopSeek.Kept u v) :
    v.getReg .x2 = s.getReg .x2 :=
  (k.regs .x2 (by decide)).trans ((a.regs .x2 (by decide)).trans b.stack)

#print axioms InsertKeep.third_stack
end Alias29.U2752.HT3.Launch
