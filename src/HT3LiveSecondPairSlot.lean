import HT3LiveSecondPairListRead

/-! Statement and proofs; built by the lead before landing.

After the second pair, the finish word of the frame 257 list gives the table slot. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.slot_of_word {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) (finish : TopSeek.word v (Frames.addr 257) 4 = 0x48f7f8) :
    TopHash.slot t = 0x48f7f8 := by
  have h0 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 4) = Frames.addr 257 := by
    decide +kernel
  have b1 : byteOffset (BitVec.ofNat 64 4) / 4 = 1 := by decide +kernel
  unfold TopSeek.word at finish
  rw [h0, b1] at finish
  unfold TopHash.slot
  rw [b.frame, b.list257_read]
  exact finish

#print axioms SecondPair.slot_of_word
end Alias29.U2752.HT3.Launch
