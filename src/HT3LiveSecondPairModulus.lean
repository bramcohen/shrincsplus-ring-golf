import HT3LiveSecondPairModulusRead

/-! Statement and proofs; built by the lead before landing.

After the second pair, the modulus word of the parent table is the divisor one. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.modulus_of_word {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) (parent : TopHash.parent t = Frames.addr 128)
    (eq : TopSeek.word v (Frames.addr 128) 12 = Uniform2752.JoinLabel.divisor 1) :
    TopHash.modulus t = Uniform2752.JoinLabel.divisor 1 := by
  have h0 : Frames.addr 128 + alignToDword (BitVec.ofNat 64 12) = Frames.addr 128 + 8 := by
    decide +kernel
  unfold TopSeek.word at eq
  rw [h0] at eq
  unfold TopHash.modulus
  rw [parent, b.modulus128_read]
  exact eq

#print axioms SecondPair.modulus_of_word
end Alias29.U2752.HT3.Launch
