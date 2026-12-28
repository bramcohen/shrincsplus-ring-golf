import HT3LiveSecondPairParentRead

/-! Statement and proofs; built by the lead before landing.

After the second pair, the parent word of frame 257 gives the parent of the table. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.parent_of_word {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) (parent : TopSeek.word v (Frames.addr 257) 20 = Frames.addr 128) :
    TopHash.parent t = Frames.addr 128 := by
  have h0 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 20) = Frames.addr 257 + 16 := by
    decide +kernel
  have b1 : byteOffset (BitVec.ofNat 64 20) / 4 = 1 := by decide +kernel
  unfold TopSeek.word at parent
  rw [h0, b1] at parent
  unfold TopHash.parent
  rw [b.frame, b.parent257_read]
  exact parent

#print axioms SecondPair.parent_of_word
end Alias29.U2752.HT3.Launch
