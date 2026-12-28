import KeygenHandoffFinish257
import HT3LiveFourthList257Read

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the fourth seek state reads the finish word of frame 257 as 0x48f7f8. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.finish257_at_fourth {sk : SecretKey} {m : Mode} {h : Hash} {s v : MachineState}
    {k : Nat} (a : Handoff0 sk s) (f : FourthSeek m h s v k) :
    TopSeek.word v (HT3.Frames.addr 257) 4 = 0x48f7f8 := by
  have fin := a.finish257
  have h0 : HT3.Frames.addr 257 + alignToDword (BitVec.ofNat 64 4) = HT3.Frames.addr 257 := by
    decide +kernel
  unfold TopSeek.word at fin ⊢
  rw [h0] at fin ⊢
  rw [f.list257_read]
  exact fin

#print axioms Handoff0.finish257_at_fourth
end Alias29.U2752.KeygenPath
