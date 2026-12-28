import HT3LaunchFourthStore2752
import HT3LiveTwinExitKeep

/-! Statement and proofs; built by the lead before landing.

After the twin scan from a fresh entry of the fourth tip, the word at frame 514 is as it was before the
scan. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem FreshEntry.fourth_exit_sibling_read {m : Mode} {h : Hash} {v u x : MachineState} {a : BitVec 256}
    {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) (out : TopTwins.Exit u x 0 base) :
    x.getMem (Frames.addr 514) = u.getMem (Frames.addr 514) := by
  apply out.keep_other (Frames.addr 514)
  · rw [e.frame]
    decide
  · rw [e.slot]
    decide
  · intro i hi
    exact absurd hi (Nat.not_lt_zero _)

#print axioms FreshEntry.fourth_exit_sibling_read
end Alias29.U2752.HT3.Launch
