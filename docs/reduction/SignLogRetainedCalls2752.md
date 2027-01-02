# Preserve the successful upper callbacks

A path body currently returns the heap view and the digit bounds.
They omit the input state of the successful draw. Strengthen the
induction at precisely the round that still has both states.

* For tree l with parent h', define SelectedUpper h l t to mean
  there is an input v with Completed h' v t (h (query h' v)) and
  Back h' t 1. Index FinishAt by the actual hash h. Its no-heap
  branch is unchanged. At some heap require both Won and SelectedUpper.
  pairedTurn already sees both Completed and Back in its success case.
  Use the two separate input states and the common hash. Appending a
  retry prefix carries the final result unchanged. Zero and resume
  never create a successful callback record.
* Carry this conjunct from the physical FinishRun through matchModels
  into the success alternative of AlignedAt, then through ProductAt.
  Also retain the safe memory frame already given to productOfReturns.
  When lowerBodyFromReport builds its stage, store the request, frame
  and selected callback at stage.first alongside stage.last = u.
  This does not require a new hypothesis at entry.
* In headPrior keep all three records with the same prior. For a
  lower invocation at s the pre-callback state v and result t satisfy
  Preserved s t and Preserved v t, the latter by LowerCall.kept.
  Thus the safe words of v are those of s. In particular the parent
  leaf and packed position are the request's decoded coordinates.
  The target at s is exactly the prior's call0, call1 or call2 target
  for that parent. These are the three read equations in upperDraw.
* Choose C(0) to be the owner input and each C(l+1) to be the
  corresponding pre-callback state. Keep their equality to the actual
  callback records in one witness so later path and column proofs use
  those very states. No arbitrary heap view implies a successful draw.
