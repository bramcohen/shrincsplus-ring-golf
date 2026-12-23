import ReadBufferExt
import RunOutputExact

/-! UNTESTED. A successful keygen execution whose final memory holds the 16 public-key bytes at
the layout's public key offset returns exactly that public key. The condition is on final memory
only, not on any particular last instruction. -/

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv ShrincsGolfCandidate.S2795.Machine.Base

theorem Submission.keygen_run_output_of_final (submission : Submission) (hash : Hash)
    (secretKey : Input submission.sizes .keygen) (pk : Output submission.sizes .keygen)
    (e : Riscv.Execution)
    (he : e = evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
      (initialState submission .keygen secretKey)))
    (hx : e.exit = .success)
    (hm : ∀ j, j < 16 → e.state.getByte (BitVec.ofNat 64 (submission.layout.publicKey + j)) =
      pk.extractLsb' (8 * j) 8) :
    (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk := by
  subst he
  rw [Submission.run_output_of_success submission hash .keygen secretKey hx]
  simp only [readOutput]
  rw [readBuffer_eq_of_bytes _ _ _ pk hm]

#print axioms Submission.keygen_run_output_of_final
end ShrincsGolf
