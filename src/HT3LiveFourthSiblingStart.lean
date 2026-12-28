import HT3LiveFourthSiblingRead
import HT3LiveFourthExitSiblingRead
import HT3LiveSaveStartWord

/-! Statement and proofs; built by the lead before landing.

After the twin scan from a fresh entry of the fourth tip, the start word of frame 514 is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem FourthSeek.sibling_start {m : Mode} {h : Hash} {s v u x : MachineState} {k : Nat}
    {ans : BitVec 256} {base : Word} (a : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 514) 0 = 0x4bbe20 :=
  (Group.save_start_word ((e.fourth_exit_sibling_read out).trans e.fourth_sibling_read)).trans a.start

#print axioms FourthSeek.sibling_start
end Alias29.U2752.HT3.Launch
