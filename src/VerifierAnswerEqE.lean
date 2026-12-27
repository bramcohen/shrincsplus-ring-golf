import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier is the message query of the salt read from its input bytes; the whole answer is behind an opaque wrapper. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem answer_def (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

irreducible_def answerOf (h : Hash) (input : ShrincsGolf.Input size .verify) :=
  answer h input

theorem answerOf_eq (h : Hash) (input : ShrincsGolf.Input size .verify)
    (c : Contest.SaltWire.Salt) (e : SaltReader.salt input.2.2 0 64 64 28 = c) :
    answerOf h input = h (msg c input.1) := by
  rw [answerOf_def, answer_def, e]

#print axioms answer_def
#print axioms answerOf_eq
end Alias29.U2752.Verifier.Locate
