import HT3LiveFourthList257Read
import HT3LaunchParentFields2752

/-! Statement and proofs; built by the lead before landing.

The fourth seek state reads the start word of frame 257 as in the parent fields. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.start257 {m : Mode} {h : Hash} {s v : MachineState} {k : Nat}
    (f : FourthSeek m h s v k) (p : ParentFields s) :
    TopSeek.word v (Frames.addr 257) 0 = 0x48f7f8 := by
  have h0 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 0) = Frames.addr 257 := by
    decide +kernel
  have st := p.start
  unfold TopSeek.word at st ⊢
  rw [h0] at st ⊢
  rw [f.list257_read]
  exact st

#print axioms FourthSeek.start257
end Alias29.U2752.HT3.Launch
