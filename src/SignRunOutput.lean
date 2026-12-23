import ReadBufferExt
import RunOutputExact

/-! UNTESTED. A successful sign execution whose final memory holds the signature bytes at the
layout's signature offset returns exactly that signature, for any signature length. -/

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv ShrincsGolfCandidate.S2795.Machine.Base

theorem Submission.sign_run_output_of_final (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .sign) (sig : Output submission.sizes .sign)
    (e : Riscv.Execution)
    (he : e = evalWithAnswerFn hash (Riscv.execute (submission.image .sign) CYCLE_LIMIT
      (initialState submission .sign input)))
    (hx : e.exit = .success)
    (hm : ∀ j, j < submission.sizes.signature →
      e.state.getByte (BitVec.ofNat 64 (submission.layout.signature + j)) =
        sig.extractLsb' (8 * j) 8) :
    (evalWithAnswerFn hash (submission.run .sign input)).output = some sig := by
  subst he
  rw [Submission.run_output_of_success submission hash .sign input hx]
  simp only [readOutput]
  rw [readBuffer_eq_of_bytes _ _ _ sig hm]

#print axioms Submission.sign_run_output_of_final
end ShrincsGolf
