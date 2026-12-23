import ShrincsGolf.Programs

/-! UNTESTED. The list loop of `everyMessageSucceeds` for an arbitrary message list and initial
boolean, written exactly as in `Programs.lean`. `everyMessageSucceeds` is this loop on
`Finset.univ.toList` from `true` (by `rfl`). Nil and cons equations: the empty loop returns the
initial boolean, and a cons runs the honest experiment for the head, then continues with the
accumulator `init && success`. -/

namespace ShrincsGolf
open OracleComp

noncomputable def Submission.everyLoop (submission : Submission) (secretKey : SecretKey)
    (l : List Message) (init : Bool) : OracleComp HashSpec Bool := do
  let mut allSucceeded := init
  for message in l do
    let result ← submission.honest secretKey message
    allSucceeded := allSucceeded && result.success
  return allSucceeded

theorem Submission.everyMessageSucceeds_eq_loop (submission : Submission) (secretKey : SecretKey) :
    submission.everyMessageSucceeds secretKey =
      submission.everyLoop secretKey (Finset.univ : Finset Message).toList true := rfl

theorem Submission.everyLoop_nil (submission : Submission) (secretKey : SecretKey) (init : Bool) :
    submission.everyLoop secretKey [] init = pure init := by
  simp [Submission.everyLoop]

theorem Submission.everyLoop_cons (submission : Submission) (secretKey : SecretKey)
    (m : Message) (l : List Message) (init : Bool) :
    submission.everyLoop secretKey (m :: l) init =
      (submission.honest secretKey m >>= fun r =>
        submission.everyLoop secretKey l (init && r.success)) := by
  simp [Submission.everyLoop, List.forIn_cons, bind_assoc]

#print axioms Submission.everyLoop_cons
end ShrincsGolf
