import HT3LaunchFourthStore2752
import HT3LiveTwinExitKeep

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the parent word of frame 515 is as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_parent_read {m : Mode} {h : Hash} {v u x : MachineState} {a : BitVec 256} {base : Word}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) (out : TopTwins.Exit u x 0 base) :
    x.getMem (Frames.addr 515 + 16) = u.getMem (Frames.addr 515 + 16) := by
  refine out.keep_other _ ?_ ?_ (fun i hi => absurd hi (Nat.not_lt_zero i))
  · rw [e.frame]; decide
  · rw [e.slot]; decide

#print axioms FreshEntry.fourth_exit_parent_read
end Alias29.U2752.HT3.Launch
