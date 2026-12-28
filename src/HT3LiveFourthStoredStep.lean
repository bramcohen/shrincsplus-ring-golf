import HT3LiveFourthStepRead

/-! Statement and proofs; built by the lead before landing.

After a fresh entry of the fourth tip, the step word of frame 257 is still one. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_stored_step {m : Mode} {h : Hash} {s v u : MachineState} {k : Nat}
    {ans : BitVec 256} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) :
    TopSeek.word u (Frames.addr 257) 24 = 1 := by
  have fs := f.step
  have h24 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 24) = Frames.addr 257 + 24 := by
    decide +kernel
  unfold TopSeek.word at fs ⊢
  rw [h24] at fs ⊢
  rw [e.fourth_step_read]
  exact fs

#print axioms FreshEntry.fourth_stored_step
end Alias29.U2752.HT3.Launch
