import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the frame register addresses frame 514. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_frame {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    x.getReg .x4 = Frames.addr 514 :=
  (out.regs .x4 (by decide)).trans e.frame

#print axioms ThirdEntry.exit_frame
end Alias29.U2752.HT3.Launch
