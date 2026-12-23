import KeygenRunResult
import SignRunResult

/-! UNTESTED. The honest experiment succeeds exactly when there are a public key and a signature
such that keygen exits `.success` with the public key read from its final memory at the layout's
public key offset, signing exits `.success` with the signature read at the signature offset, and
verification of the message with exactly that key and signature exits `.success`. One hash. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.honest_success_iff_readback (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = true ↔
      ∃ (pk : PublicKey) (sig : Bytes submission.sizes.signature),
        ((submission.exec hash .keygen secretKey).exit = .success ∧
          Riscv.readBuffer (submission.exec hash .keygen secretKey).state
            submission.layout.publicKey 16 = pk) ∧
        ((submission.exec hash .sign (secretKey, message)).exit = .success ∧
          Riscv.readBuffer (submission.exec hash .sign (secretKey, message)).state
            submission.layout.signature submission.sizes.signature = sig) ∧
        (submission.exec hash .verify (message, pk, sig)).exit = .success := by
  rw [Submission.honest_success_iff]
  constructor
  · rintro ⟨pk, sig, hk, hs, hv⟩
    exact ⟨pk, sig, (Submission.run_keygen_output_eq_some_iff submission hash secretKey pk).1 hk,
      (Submission.run_sign_output_eq_some_iff submission hash (secretKey, message) sig).1 hs,
      (Submission.run_output_isSome_iff submission hash .verify _).1 hv⟩
  · rintro ⟨pk, sig, hk, hs, hv⟩
    exact ⟨pk, sig, (Submission.run_keygen_output_eq_some_iff submission hash secretKey pk).2 hk,
      (Submission.run_sign_output_eq_some_iff submission hash (secretKey, message) sig).2 hs,
      (Submission.run_output_isSome_iff submission hash .verify _).2 hv⟩

#print axioms Submission.honest_success_iff_readback
end ShrincsGolf
