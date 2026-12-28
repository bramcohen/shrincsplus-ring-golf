import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the end word of frame 514 is 0x4bbe40. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_finish {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    (extractWord32 (x.getMem (Frames.addr 514)) 1).toNat = 0x4bbe40 := by
  have hEnd := out.newEnd
  rw [e.frame, e.slot] at hEnd
  first | exact hEnd.trans (by decide +kernel) | exact hEnd.trans rfl

#print axioms ThirdEntry.exit_finish
end Alias29.U2752.HT3.Launch
