import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier is the message query of the salt read from its input bytes. The
salt read is kept out of every theorem type that the kernel has to compare: an opaque wrapper of the salt read. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem answer_def (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

irreducible_def saltOf (input : ShrincsGolf.Input size .verify) : Contest.SaltWire.Salt :=
  SaltReader.salt input.2.2 0 64 64 28

theorem answer_salt (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (saltOf input) input.1) := by
  rw [saltOf_def]
  exact answer_def h input

theorem saltOf_eq (input : ShrincsGolf.Input size .verify) (c : Contest.SaltWire.Salt)
    (e : SaltReader.salt input.2.2 0 64 64 28 = c) : saltOf input = c := by
  rw [saltOf_def]
  exact e

theorem answer_eq (h : Hash) (input : ShrincsGolf.Input size .verify)
    (c : Contest.SaltWire.Salt) (e : saltOf input = c) :
    answer h input = h (msg c input.1) := by
  rw [answer_salt, e]

#print axioms answer_def
#print axioms answer_salt
#print axioms saltOf_eq
#print axioms answer_eq
end Alias29.U2752.Verifier.Locate
