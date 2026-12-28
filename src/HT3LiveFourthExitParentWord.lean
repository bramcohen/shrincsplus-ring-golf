import HT3LiveFourthExitParentRead

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the parent word of frame 515 is as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_parent_word {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 515) 20 = TopSeek.word u (Frames.addr 515) 20 := by
  have h20 : Frames.addr 515 + alignToDword (BitVec.ofNat 64 20) = Frames.addr 515 + 16 := by
    decide +kernel
  unfold TopSeek.word
  rw [h20, e.fourth_exit_parent_read out]

#print axioms FreshEntry.fourth_exit_parent_word
end Alias29.U2752.HT3.Launch
