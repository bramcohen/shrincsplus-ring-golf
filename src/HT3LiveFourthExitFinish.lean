import HT3LaunchFourthStore2752
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the end word of frame 515 is 0x4bbfa8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_finish {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) :
    (extractWord32 (x.getMem (Frames.addr 515)) 1).toNat = 0x4bbfa8 := by
  have hEnd := out.newEnd
  rw [e.frame, e.slot] at hEnd
  first | exact hEnd.trans (by decide +kernel) | exact hEnd.trans rfl

#print axioms FreshEntry.fourth_exit_finish
end Alias29.U2752.HT3.Launch
