import HT3LiveFourthExitStack
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry and a kept seek step, the stack register is as before the entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_kept_stack {m : Mode} {h : Hash} {v u x y : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y) :
    y.getReg .x2 = v.getReg .x2 :=
  (kept.regs .x2 (by decide)).trans (e.fourth_exit_stack out)

#print axioms FreshEntry.fourth_exit_kept_stack
end Alias29.U2752.HT3.Launch
