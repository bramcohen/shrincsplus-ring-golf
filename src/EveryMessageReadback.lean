import EveryMessageUniv
import HonestSuccessReadback

/-! UNTESTED. Fixed-oracle every-message success through readback conditions, sharing the single
keygen witness. The keygen run depends on the secret key only, so its exit and public-key readback
are common to all messages; one message `m0` extracts them. Then every message succeeds exactly when
keygen exits successfully and, for each message, some signature is read back from a successful
sign run and the verify run on `(message, keygen key, signature)` exits successfully. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.every_true_iff_readback (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (m0 : Message) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) = true ↔
      (submission.exec hash .keygen secretKey).exit = .success ∧
      ∀ m : Message, ∃ sig : Bytes submission.sizes.signature,
        ((submission.exec hash .sign (secretKey, m)).exit = .success ∧
          Riscv.readBuffer (submission.exec hash .sign (secretKey, m)).state
            submission.layout.signature submission.sizes.signature = sig) ∧
        (submission.exec hash .verify (m,
          Riscv.readBuffer (submission.exec hash .keygen secretKey).state
            submission.layout.publicKey 16, sig)).exit = .success := by
  rw [Submission.every_true_iff]
  constructor
  · intro h
    obtain ⟨_, _, ⟨hk, _⟩, _, _⟩ :=
      (Submission.honest_success_iff_readback submission hash secretKey m0).1 (h m0)
    refine ⟨hk, fun m => ?_⟩
    obtain ⟨pk, sig, ⟨_, hpk⟩, hs, hv⟩ :=
      (Submission.honest_success_iff_readback submission hash secretKey m).1 (h m)
    subst hpk
    exact ⟨sig, hs, hv⟩
  · rintro ⟨hk, h⟩ m
    obtain ⟨sig, hs, hv⟩ := h m
    exact (Submission.honest_success_iff_readback submission hash secretKey m).2
      ⟨_, sig, ⟨hk, rfl⟩, hs, hv⟩

#print axioms Submission.every_true_iff_readback
end ShrincsGolf
