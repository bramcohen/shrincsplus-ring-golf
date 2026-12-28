import HT3LiveFourthStartRead
import HT3LiveSavedTipStart
import HT3LaunchFourthTip2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan from the fourth fresh entry, the start word of frame 515 is 0x4bbf88. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_return_start {m : Mode} {h : Hash} {v u x : MachineState}
    {buf head par : Word} {a : BitVec 256} {base : Word}
    (tip : FreshTip m v (Frames.addr 515) par buf head 0x4bbf88)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 515) 0 = 0x4bbf88 :=
  Group.saved_tip_start (j := 515) tip.frame tip.start e.fourth_start_read e.frame out

#print axioms FreshEntry.fourth_return_start
end Alias29.U2752.HT3.Launch
