import HT3LiveFourthModulus128Read

/-! Statement and proofs; built by the lead before landing.

The fourth seek state keeps the modulus word of frame 128 as a seek word. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.modulus128_word {m : Mode} {h : Hash} {s v : MachineState} {k : Nat}
    (f : FourthSeek m h s v k)
    (eq : TopSeek.word s (Frames.addr 128) 12 = Uniform2752.JoinLabel.divisor 1) :
    TopSeek.word v (Frames.addr 128) 12 = Uniform2752.JoinLabel.divisor 1 := by
  have h0 : Frames.addr 128 + alignToDword (BitVec.ofNat 64 12) = Frames.addr 128 + 8 := by
    decide +kernel
  unfold TopSeek.word at eq ⊢
  rw [h0] at eq ⊢
  rw [f.modulus128_read]
  exact eq

#print axioms FourthSeek.modulus128_word
end Alias29.U2752.HT3.Launch
