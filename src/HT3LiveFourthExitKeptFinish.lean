import HT3LiveFourthExitFinish
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry and a kept seek step, the end word of frame 515 is 0x4bbfa8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_kept_finish {m : Mode} {h : Hash} {v u x y : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y) :
    (extractWord32 (y.getMem (Frames.addr 515)) 1).toNat = 0x4bbfa8 := by
  have same : y.getMem (Frames.addr 515) = x.getMem (Frames.addr 515) := congrFun kept.mem _
  rw [same]
  exact e.fourth_exit_finish out

#print axioms FreshEntry.fourth_exit_kept_finish
end Alias29.U2752.HT3.Launch
