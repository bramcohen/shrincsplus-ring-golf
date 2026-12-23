import EveryMessageUniv

/-! UNTESTED. The failing side, keeping exactly the boolean `everyMessageSucceeds` returns under a
fixed answer function: it is `false` exactly when some message's honest experiment fails. No
distributions. -/

namespace ShrincsGolf
open OracleComp

theorem Submission.every_false_iff (submission : Submission) (hash : Hash)
    (secretKey : SecretKey) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secretKey) = false ↔
      ∃ m : Message, (evalWithAnswerFn hash (submission.honest secretKey m)).success = false := by
  rw [← Bool.not_eq_true, Submission.every_true_iff]
  constructor
  · intro h
    by_contra hne
    exact h fun m => by
      by_contra hm
      exact hne ⟨m, by simpa using hm⟩
  · rintro ⟨m, hm⟩ h
    have := h m
    rw [hm] at this
    exact Bool.false_ne_true this

#print axioms Submission.every_false_iff
end ShrincsGolf
