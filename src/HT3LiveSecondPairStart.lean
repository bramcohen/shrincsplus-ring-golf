import HT3LiveSecondPairListRead

/-! Statement and proofs; built by the lead before landing.

After the second pair, the start word of the frame 257 list gives the table start. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.start_of_word {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) (start : TopSeek.word v (Frames.addr 257) 0 = 0x48f7f8) :
    TopHash.start t = 0x48f7f8 := by
  have h0 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 0) = Frames.addr 257 := by
    decide +kernel
  have b0 : byteOffset (BitVec.ofNat 64 0) / 4 = 0 := by decide +kernel
  unfold TopSeek.word at start
  rw [h0, b0] at start
  unfold TopHash.start
  rw [b.frame, b.list257_read]
  exact start

#print axioms SecondPair.start_of_word
end Alias29.U2752.HT3.Launch
