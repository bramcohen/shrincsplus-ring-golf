import HT3LiveFourthParent257Read

/-! Statement and proofs; built by the lead before landing.

The fourth seek state reads the parent word of frame 257 as before. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.parent257_word {m : Mode} {h : Hash} {s v : MachineState} {k : Nat}
    (f : FourthSeek m h s v k)
    (hp : TopSeek.word s (Frames.addr 257) 20 = Frames.addr 128) :
    TopSeek.word v (Frames.addr 257) 20 = Frames.addr 128 := by
  have h0 : Frames.addr 257 + alignToDword (BitVec.ofNat 64 20) = Frames.addr 257 + 16 := by
    decide +kernel
  unfold TopSeek.word at hp ⊢
  rw [h0] at hp ⊢
  rw [f.parent257_read]
  exact hp

#print axioms FourthSeek.parent257_word
end Alias29.U2752.HT3.Launch
