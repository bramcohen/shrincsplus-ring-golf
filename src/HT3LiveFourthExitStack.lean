import HT3LiveExitRegs
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the stack register is as before the entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_stack {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : x.getReg .x2 = v.getReg .x2 :=
  (out.live_regs .x2 (by decide)).trans (e.regs .x2 (by decide))

#print axioms FreshEntry.fourth_exit_stack
end Alias29.U2752.HT3.Launch
