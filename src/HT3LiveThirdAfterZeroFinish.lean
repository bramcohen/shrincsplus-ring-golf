import HT3LiveThirdExitFinish

/-! Statement and proofs; built by the lead before landing.

After the third entry, the twin scan exit and the return to frame 257, the end word of frame 514 is 0x4bbe40. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.after_zero_finish {m : Mode} {h : Hash} {s v u x w : MachineState}
    {base : Word} (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base)
    (back : TopSeek.AfterZero (Frames.addr 257) x w) :
    (extractWord32 (w.getMem (Frames.addr 514)) 1).toNat = 0x4bbe40 := by
  rw [back.keep (Frames.addr 514) (by decide +kernel)]
  exact e.exit_finish out

#print axioms ThirdEntry.after_zero_finish
end Alias29.U2752.HT3.Launch
