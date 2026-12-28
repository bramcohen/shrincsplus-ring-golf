import HT3LiveEmptyExitMemory
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the parent word of frame 514 is as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_parent_read {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    x.getMem (Frames.addr 514 + 16) = u.getMem (Frames.addr 514 + 16) :=
  out.zero_exit_mem (Frames.addr 514 + 16) (by rw [e.frame]; decide +kernel)

#print axioms ThirdEntry.exit_parent_read
end Alias29.U2752.HT3.Launch
