import HT3LiveFourthMode
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the mode register is zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_mode {m : Mode} {h : Hash} {s v u x : MachineState} {k : Nat}
    {ans : BitVec 256} {base : Word} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) (out : TopTwins.Exit u x 0 base) :
    x.getReg .x7 = 0 :=
  (out.regs .x7 (by decide)).trans (FreshEntry.fourth_mode f e)

#print axioms FreshEntry.fourth_exit_mode
end Alias29.U2752.HT3.Launch
