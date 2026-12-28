import HT3LiveFourthStoredStep
import HT3LiveFourthExitStepRead

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the step word of frame 257 is still one. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_return_step {m : Mode} {h : Hash} {s v u x : MachineState} {k : Nat}
    {ans : BitVec 256} {base : Word} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 257) 24 = 1 := by
  have st := FreshEntry.fourth_stored_step f e
  have h24 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 24) = Frames.addr 257 + 24 := by
    decide +kernel
  unfold TopSeek.word at st ⊢
  rw [h24] at st ⊢
  rw [e.fourth_exit_step_read out]
  exact st

#print axioms FreshEntry.fourth_return_step
end Alias29.U2752.HT3.Launch
