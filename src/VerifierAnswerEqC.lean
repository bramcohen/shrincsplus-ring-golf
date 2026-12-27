import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier is the message query of the salt read from its input bytes. The
salt read is kept out of every theorem type that the kernel has to compare: the equation is stated on the numeric value of the salt. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem answer_def (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

theorem answer_eq (h : Hash) (input : ShrincsGolf.Input size .verify) (n : Nat)
    (e : (SaltReader.salt input.2.2 0 64 64 28).val = n) :
    answer h input = h (msg ((n : Nat) : Contest.SaltWire.Salt) input.1) := by
  rw [answer_def, ← e, ZMod.natCast_zmod_val]

#print axioms answer_def
#print axioms answer_eq
end Alias29.U2752.Verifier.Locate
