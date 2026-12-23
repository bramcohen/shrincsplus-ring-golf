import HonestSuccessExec

/-! UNTESTED. A keygen run returns `some pk` exactly when the evaluated execution exits
`.success` and the final memory read at the public key offset equals `pk`. With
`layout.publicKey = 32` the offset is the literal 32. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.run_keygen_output_eq_some_iff (submission : Submission) (hash : Hash)
    (secretKey : Input submission.sizes .keygen) (pk : Output submission.sizes .keygen) :
    (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk ↔
      (submission.exec hash .keygen secretKey).exit = .success ∧
        Riscv.readBuffer (submission.exec hash .keygen secretKey).state
          submission.layout.publicKey 16 = pk := by
  rw [Submission.run_output_eq]
  by_cases hx : (submission.exec hash .keygen secretKey).exit = .success
  · simp [hx, readOutput, Submission.exec]
    try exact ⟨fun h => Option.some.inj h, fun h => by rw [h]⟩
  · simp [hx, Submission.exec] at *

theorem Submission.run_keygen_output_eq_some_iff_32 (submission : Submission) (hash : Hash)
    (secretKey : Input submission.sizes .keygen) (pk : Output submission.sizes .keygen)
    (hl : submission.layout.publicKey = 32) :
    (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk ↔
      (submission.exec hash .keygen secretKey).exit = .success ∧
        Riscv.readBuffer (submission.exec hash .keygen secretKey).state 32 16 = pk := by
  rw [Submission.run_keygen_output_eq_some_iff, hl]

#print axioms Submission.run_keygen_output_eq_some_iff
end ShrincsGolf
