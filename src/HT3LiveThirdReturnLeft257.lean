import HT3LiveThirdReturnOriginal
import HT3LaunchBranchFields2752

/-! Statement and proofs; built by the lead before landing.

After the third return, the left partner field of frame 257 is the frame 514 address. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.left257 {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j)
    (f : BranchFields s) : TopSeek.word w (Frames.addr 257) 16 = Frames.addr 514 := by
  have rd : TopSeek.word w (Frames.addr 257) 16 = TopSeek.word s (Frames.addr 257) 16 := by
    unfold TopSeek.word
    rw [ThirdReturn.original_read a e b
      (p := Frames.addr 257 + alignToDword (BitVec.ofNat 64 16))
      (by unfold thirdSafe; decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact rd.trans f.left257

#print axioms ThirdReturn.left257
end Alias29.U2752.HT3.Launch
