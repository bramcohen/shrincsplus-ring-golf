import HonestSuccessExec

/-! UNTESTED. A sign run returns `some sig` exactly when the evaluated execution exits `.success`
and the final memory read at the signature offset equals `sig`. With `layout.signature = 80` the
offset is the literal 80. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.run_sign_output_eq_some_iff (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .sign) (sig : Output submission.sizes .sign) :
    (evalWithAnswerFn hash (submission.run .sign input)).output = some sig ↔
      (submission.exec hash .sign input).exit = .success ∧
        Riscv.readBuffer (submission.exec hash .sign input).state
          submission.layout.signature submission.sizes.signature = sig := by
  rw [Submission.run_output_eq]
  by_cases hx : (submission.exec hash .sign input).exit = .success
  · simp [hx, readOutput, Submission.exec]
    try exact ⟨fun h => Option.some.inj h, fun h => by rw [h]⟩
  · simp [hx, Submission.exec] at *

theorem Submission.run_sign_output_eq_some_iff_80 (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .sign) (sig : Output submission.sizes .sign)
    (hl : submission.layout.signature = 80) :
    (evalWithAnswerFn hash (submission.run .sign input)).output = some sig ↔
      (submission.exec hash .sign input).exit = .success ∧
        Riscv.readBuffer (submission.exec hash .sign input).state 80
          submission.sizes.signature = sig := by
  rw [Submission.run_sign_output_eq_some_iff, hl]

#print axioms Submission.run_sign_output_eq_some_iff
end ShrincsGolf
