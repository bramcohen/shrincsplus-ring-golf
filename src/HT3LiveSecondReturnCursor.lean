import HT3LiveSecondReturnCursorRead

/-! Statement and proofs; built by the lead before landing.

After the empty update following the second pair, the cursor word of frame 257 is still 0x4bbe40. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_cursor {m : Mode} {h : Hash} {s v t u : MachineState} {a : BitVec 256}
    (b : SecondPair m h s v t) (e : EmptyUpdate t u 0x48f7f8 0x4bbe20 0x4bbf88 a 1) :
    TopSeek.word u (Frames.addr 257) 28 = 0x4bbe40 := by
  have st := b.cursor
  have h24 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 28) = Frames.addr 257 + 24 := by
    decide +kernel
  unfold TopSeek.word at st ⊢
  rw [h24] at st ⊢
  rw [b.inserted_cursor_read e]
  exact st

#print axioms SecondPair.inserted_cursor
end Alias29.U2752.HT3.Launch
