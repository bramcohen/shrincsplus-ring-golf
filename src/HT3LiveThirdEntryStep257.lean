import HT3LiveThirdSeekStep
import HT3LiveThirdEntrySafe

/-! Statement and proofs; built by the lead before landing.

After the third entry, the step word of frame 257 is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.step257 {m : Mode} {h : Hash} {s v u : MachineState}
    (a : ThirdSeek m h s v) (fields : BranchFields s) (e : ThirdEntry m h s v u) :
    TopSeek.word u (Frames.addr 257) 24 = 0 := by
  have hs := a.step257 fields
  have r : u.getMem (Frames.addr 257 + alignToDword (BitVec.ofNat 64 24)) =
      v.getMem (Frames.addr 257 + alignToDword (BitVec.ofNat 64 24)) :=
    e.safe_read (by unfold thirdSafe; decide +kernel)
  unfold TopSeek.word at hs ⊢
  rw [r]
  exact hs

#print axioms ThirdEntry.step257
end Alias29.U2752.HT3.Launch
