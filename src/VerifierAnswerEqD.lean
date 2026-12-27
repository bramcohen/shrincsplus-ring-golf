import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier is the message query of the salt read from its input bytes; the rewrite is proved on a free byte string and message, and the verifier input only enters through Eq.trans. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem answer_def (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

theorem answer_gen (h : Hash) (m : Message) (z : Bytes 2752) (c : Contest.SaltWire.Salt)
    (e : SaltReader.salt z 0 64 64 28 = c) :
    h (msg (SaltReader.salt z 0 64 64 28) m) = h (msg c m) := by
  rw [e]

theorem answer_eq (h : Hash) (input : ShrincsGolf.Input size .verify)
    (c : Contest.SaltWire.Salt) (e : SaltReader.salt input.2.2 0 64 64 28 = c) :
    answer h input = h (msg c input.1) :=
  (answer_def h input).trans (answer_gen h input.1 input.2.2 c e)

#print axioms answer_def
#print axioms answer_gen
#print axioms answer_eq
end Alias29.U2752.Verifier.Locate
