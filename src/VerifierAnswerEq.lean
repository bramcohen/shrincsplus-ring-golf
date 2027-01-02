import VerifierPositionLoaded

/-! Statement and proofs; built by the lead before landing.

The first HASH of the verifier is the message query of the salt read from its input bytes.

`answer_eq` is stated at `@Eq (BitVec 256)`, and this is essential. `Hash = QueryImpl HashSpec Id`
is a dependent function, so `answer h input : Id (HashSpec.Range (msg (SaltReader.salt …) m))`
and `h (msg c m) : Id (HashSpec.Range (msg c m))`. Written as `answer h input = h (msg c m)`, `=`
takes its type from the left side. The kernel must then show
`Range (msg (salt …) m) ≡ Range (msg c m)`. Both sides have the head `Range`, so it compares the
arguments first, unfolding `msg`, `mkQuery`, `words` and `packWords` on symbolic data, and runs
out of memory. The statement alone, even with a placeholder proof, exceeds 16 GB.
At `BitVec 256` each side reduces to `BitVec 256` by unfolding `Range` (`HashSpec = ofFn fun _ =>
BitVec 256`). The `rw` motive `fun x => h (msg x m) = h (msg c m)` is then also checked at
`BitVec 256`. A term proof through `Eq.trans` with `answer_def` puts the `Range` type back and
fails in the same way. No hypotheses beyond `e`. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem answer_def (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

/-- The answer is the HASH of the message query at the salt `c` read from the input. Stated at
`BitVec 256`; see the module note. -/
theorem answer_eq (h : Hash) (input : ShrincsGolf.Input size .verify)
    (c : Contest.SaltWire.Salt) (e : SaltReader.salt input.2.2 0 64 64 28 = c) :
    @Eq (BitVec 256) (answer h input) (h (msg c input.1)) := by
  rw [answer_def, e]

#print axioms answer_def
#print axioms answer_eq
end Alias29.U2752.Verifier.Locate
