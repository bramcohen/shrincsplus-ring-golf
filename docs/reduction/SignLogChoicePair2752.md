# Combining separate owner outcomes

## Approach

Keep the three comparison predicates and their shared ready states.
At the final state ask for successful execution only on a selected issue,
and the stopped miss only on a selected retry.

## Estimate

The same 45-step reserve covers either the final halt or the handler
and restore. Each branch uses only its own reserve.

## Proof

Project the success clauses and the one-step halt allowance into the
issue-only theorem. Project the three full comparisons and the owner
miss implication into the retry theorem. The chosen owner target in each
projection is the target transferred through the three tree passes.
