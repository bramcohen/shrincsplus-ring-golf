import HT3LaunchRightStore2752
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the frame register is still the address of frame 513. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_frame {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) : x.getReg .x4 = Frames.addr 513 :=
  (out.regs .x4 (by decide)).trans e.frame

#print axioms RightEntry.exit_frame
end Alias29.U2752.HT3.Launch
