import HT3LiveThirdReturnOriginal
import HT3LaunchBranchFields2752

/-! Statement and proofs; built by the lead before landing.

After the third return, the room check of frame 257 still holds. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.room257 {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j)
    (f : BranchFields s) :
    (TopSeek.word w (Frames.addr 257) 4).ult (TopSeek.word w (Frames.addr 257) 8) = true := by
  have rd4 : TopSeek.word w (Frames.addr 257) 4 = TopSeek.word s (Frames.addr 257) 4 := by
    unfold TopSeek.word
    rw [ThirdReturn.original_read a e b
      (p := Frames.addr 257 + alignToDword (BitVec.ofNat 64 4))
      (by unfold thirdSafe; decide +kernel) (by decide +kernel) (by decide +kernel)]
  have rd8 : TopSeek.word w (Frames.addr 257) 8 = TopSeek.word s (Frames.addr 257) 8 := by
    unfold TopSeek.word
    rw [ThirdReturn.original_read a e b
      (p := Frames.addr 257 + alignToDword (BitVec.ofNat 64 8))
      (by unfold thirdSafe; decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [rd4, rd8]
  exact f.room257

#print axioms ThirdReturn.room257
end Alias29.U2752.HT3.Launch
