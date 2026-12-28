import HT3LiveEmptyExitMemory
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the step word of frame 257 is as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_step_read {m : Mode} {h : Hash} {v u x : MachineState}
    {ans : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans)
    (out : TopTwins.Exit u x 0 base) :
    x.getMem (Frames.addr 257 + 24) = u.getMem (Frames.addr 257 + 24) :=
  out.zero_exit_mem _ (by rw [e.frame]; decide +kernel)

#print axioms FreshEntry.fourth_exit_step_read
end Alias29.U2752.HT3.Launch
