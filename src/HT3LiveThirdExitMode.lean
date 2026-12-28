import HT3LiveThirdMode
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the mode register is zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_mode {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    x.getReg .x7 = 0 :=
  (out.regs .x7 (by decide)).trans (ThirdEntry.zero_mode a e)

#print axioms ThirdEntry.exit_mode
end Alias29.U2752.HT3.Launch
