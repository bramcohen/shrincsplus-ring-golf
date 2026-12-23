import EveryMessageUniv
import ShortHonestRead

/-! UNTESTED. The every-message criterion instantiated with shortened executions. Under the
per-input fuel hypotheses (one keygen fuel `ak` for the secret key, a sign fuel `ag` per message and
a verify fuel `av` per message, key and signature), every message succeeds exactly when for each
message some sign fuel `ag` whose run is complete gives the short-run readback condition of
`honest_success_iff_short`. No `CYCLE_LIMIT` execution appears in the right side. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.every_true_iff_short (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (ak : Nat) (hak : ak ≤ CYCLE_LIMIT)
    (hck : (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
      (initialState submission .keygen secretKey))).cycles < ak)
    (hg : ∀ m : Message, ∃ ag, ag ≤ CYCLE_LIMIT ∧
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
        (initialState submission .sign (secretKey, m)))).cycles < ag)
    (hv : ∀ (m : Message) (pk : PublicKey) (sig : Bytes submission.sizes.signature),
      ∃ av, av ≤ CYCLE_LIMIT ∧
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
          (initialState submission .verify (m, pk, sig)))).cycles < av) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) = true ↔
      ∀ m : Message, ∃ ag, ag ≤ CYCLE_LIMIT ∧
        (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
          (initialState submission .sign (secretKey, m)))).cycles < ag ∧
        ∃ (pk : PublicKey) (sig : Bytes submission.sizes.signature),
          ((evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
              (initialState submission .keygen secretKey))).exit = .success ∧
            Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
              (initialState submission .keygen secretKey))).state
                submission.layout.publicKey 16 = pk) ∧
          ((evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
              (initialState submission .sign (secretKey, m)))).exit = .success ∧
            Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
              (initialState submission .sign (secretKey, m)))).state
                submission.layout.signature submission.sizes.signature = sig) ∧
          ∃ av, av ≤ CYCLE_LIMIT ∧
            (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
              (initialState submission .verify (m, pk, sig)))).cycles < av ∧
            (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
              (initialState submission .verify (m, pk, sig)))).exit = .success := by
  rw [Submission.every_true_iff]
  constructor
  · intro h m
    obtain ⟨ag, hag, hcg⟩ := hg m
    exact ⟨ag, hag, hcg,
      (Submission.honest_success_iff_short submission hash secretKey m ak hak hck ag hag hcg
        (hv m)).1 (h m)⟩
  · intro h m
    obtain ⟨ag, hag, hcg, hr⟩ := h m
    exact (Submission.honest_success_iff_short submission hash secretKey m ak hak hck ag hag hcg
      (hv m)).2 hr

#print axioms Submission.every_true_iff_short
end ShrincsGolf
