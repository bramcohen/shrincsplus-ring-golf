import ShortRunResult
import HonestSuccessReadback

/-! UNTESTED. Honest success from three short witnesses, with no `CYCLE_LIMIT` execution premise left
in the conclusion. Keygen and sign each have a fuel `a ≤ CYCLE_LIMIT` whose run has cycles below
`a`; the verify witness depends on the key and signature read back, so it is a function of them.
Honest success then holds exactly when the keygen and sign `a`-step runs exit successfully with the
read-back key and signature and some verify fuel `av` (complete by its own witness) exits
successfully. Each full-fuel `exec` is replaced by its short run through `capfinish`. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.exec_eq_short (submission : Submission) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) (a : Nat) (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute (submission.image program) a
      (initialState submission program input))).cycles < a) :
    submission.exec hash program input =
      evalWithAnswerFn hash (Riscv.execute (submission.image program) a
        (initialState submission program input)) :=
  (evaluated_execute_complete (submission.image program) hash a
    (initialState submission program input) ha hc).2

theorem Submission.honest_success_iff_short (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) (message : Message)
    (ak : Nat) (hak : ak ≤ CYCLE_LIMIT)
    (hck : (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
      (initialState submission .keygen secretKey))).cycles < ak)
    (ag : Nat) (hag : ag ≤ CYCLE_LIMIT)
    (hcg : (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
      (initialState submission .sign (secretKey, message)))).cycles < ag)
    (hv : ∀ (pk : PublicKey) (sig : Bytes submission.sizes.signature), ∃ av, av ≤ CYCLE_LIMIT ∧
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
        (initialState submission .verify (message, pk, sig)))).cycles < av) :
    (evalWithAnswerFn hash (submission.honest secretKey message)).success = true ↔
      ∃ (pk : PublicKey) (sig : Bytes submission.sizes.signature),
        ((evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
            (initialState submission .keygen secretKey))).exit = .success ∧
          Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) ak
            (initialState submission .keygen secretKey))).state
              submission.layout.publicKey 16 = pk) ∧
        ((evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
            (initialState submission .sign (secretKey, message)))).exit = .success ∧
          Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) ag
            (initialState submission .sign (secretKey, message)))).state
              submission.layout.signature submission.sizes.signature = sig) ∧
        ∃ av, av ≤ CYCLE_LIMIT ∧
          (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
            (initialState submission .verify (message, pk, sig)))).cycles < av ∧
          (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) av
            (initialState submission .verify (message, pk, sig)))).exit = .success := by
  rw [Submission.honest_success_iff_readback,
    Submission.exec_eq_short submission hash .keygen secretKey ak hak hck,
    Submission.exec_eq_short submission hash .sign (secretKey, message) ag hag hcg]
  constructor
  · rintro ⟨pk, sig, hk, hs, hver⟩
    obtain ⟨av, hav, hcv⟩ := hv pk sig
    rw [Submission.exec_eq_short submission hash .verify (message, pk, sig) av hav hcv] at hver
    exact ⟨pk, sig, hk, hs, av, hav, hcv, hver⟩
  · rintro ⟨pk, sig, hk, hs, av, hav, hcv, hver⟩
    refine ⟨pk, sig, hk, hs, ?_⟩
    rw [Submission.exec_eq_short submission hash .verify (message, pk, sig) av hav hcv]
    exact hver

#print axioms Submission.honest_success_iff_short
end ShrincsGolf
