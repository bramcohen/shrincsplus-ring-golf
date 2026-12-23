import HonestSuccessIff
import RunOutputExact

/-! UNTESTED. The honest experiment succeeds exactly when the three evaluated executions exit
`.success`: keygen on the secret key, signing on the key and message, and verification on the
message with the public key and signature read from the final states of those two runs. All under
one hash; nothing about any particular image. -/

namespace ShrincsGolf
open OracleComp

/-- The evaluated execution of one program on one input under one hash. -/
noncomputable abbrev Submission.exec (submission : Submission) (hash : Hash)
    (program : Program) (input : Input submission.sizes program) : Riscv.Execution :=
  evalWithAnswerFn hash (Riscv.execute (submission.image program) CYCLE_LIMIT
    (initialState submission program input))

theorem Submission.honest_success_iff_exec (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = true ↔
      (submission.exec hash .keygen secretKey).exit = .success ∧
      (submission.exec hash .sign (secretKey, message)).exit = .success ∧
      (submission.exec hash .verify (message,
        readOutput submission.sizes submission.layout .keygen
          (submission.exec hash .keygen secretKey).state,
        readOutput submission.sizes submission.layout .sign
          (submission.exec hash .sign (secretKey, message)).state)).exit = .success := by
  rw [Submission.honest_success_iff]
  constructor
  · rintro ⟨pk, sig, hk, hs, hv⟩
    have hkx := (Submission.run_output_isSome_iff submission hash .keygen secretKey).1
      (by rw [hk]; rfl)
    have hsx := (Submission.run_output_isSome_iff submission hash .sign (secretKey, message)).1
      (by rw [hs]; rfl)
    rw [Submission.run_output_of_success submission hash .keygen secretKey hkx] at hk
    rw [Submission.run_output_of_success submission hash .sign (secretKey, message) hsx] at hs
    obtain rfl := Option.some.inj hk
    obtain rfl := Option.some.inj hs
    exact ⟨hkx, hsx, (Submission.run_output_isSome_iff submission hash .verify _).1 hv⟩
  · rintro ⟨hkx, hsx, hvx⟩
    exact ⟨_, _, Submission.run_output_of_success submission hash .keygen secretKey hkx,
      Submission.run_output_of_success submission hash .sign (secretKey, message) hsx,
      (Submission.run_output_isSome_iff submission hash .verify _).2 hvx⟩

#print axioms Submission.honest_success_iff_exec
end ShrincsGolf
