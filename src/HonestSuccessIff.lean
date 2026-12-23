import ShrincsGolf.Programs

/-! UNTESTED. The honest experiment succeeds exactly when keygen and signing return outputs and
verification accepts the key and signature those runs actually produced, all on the same oracle. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_success_iff (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = true ↔
      ∃ (pk : PublicKey) (signature : Bytes submission.sizes.signature),
        (evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk ∧
        (evalWithAnswerFn hash (submission.run .sign (secretKey, message))).output =
          some signature ∧
        (evalWithAnswerFn hash
          (submission.run .verify (message, pk, signature))).output.isSome = true := by
  rcases hk : (evalWithAnswerFn hash (submission.run .keygen secretKey)).output with _ | pk
  · simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hk]
  · rcases hg : (evalWithAnswerFn hash
        (submission.run .sign (secretKey, message))).output with _ | signature
    · simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hk, hg]
    · simp [Submission.honest, evalWithAnswerFn_bind, evalWithAnswerFn_map, hk, hg]
      refine ⟨fun h => ⟨pk, rfl, signature, rfl, h⟩, ?_⟩
      rintro ⟨pk', h1, x, h2, h3⟩
      obtain rfl := Option.some.inj h1
      obtain rfl := Option.some.inj h2
      exact h3

#print axioms Submission.honest_success_iff
end ShrincsGolf
