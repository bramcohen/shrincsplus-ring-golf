# Connecting the two startup observations at 2,752

## Approach

Use the state observed at the scan head for the visit model and the one
observed after restoring registers for physical execution. The local path
premises relate them, so no global equality of these states is needed.

## Estimate

The restore and test cost exactly 28 steps. Charging those steps once
leaves the estimate in SignLogActualCover2752 unchanged when its front
budget includes these 28 steps. The local comparison and retry bounds
remain hypotheses.

## Proof

Stop at the restore routine, compose its link with the 28 steps and use
the stored successful pair to instantiate the first live state. Suppose
the model issues. Apply the paid path implication at that state using the
separately observed startup for the visit. Compose with the prefix link
at the full interpreter limit. A successful exit contradicts missing
output. For the paid implication, specialize the reached query predicate
and the successful chain comparison at the very same HT2 entry. Rewrite
the guarded visit by the reached query lemma before invoking the local
success proof. This leaves the retry implication independent.
