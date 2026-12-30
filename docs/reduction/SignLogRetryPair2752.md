# A single comparison for issue and retry

## Approach

Use one family of reached intermediate states for the two physical
progress branches. A successful stage provides its successor and
the preserved frame. A failed stage provides the handler comparison.

## Estimate

The same four caps suffice for both branches. The 45 instructions
reserved for a failure cover the one final exit instruction on
success.

## Proof

Forget the frame component of each successful successor to obtain
the issue transfer. Use the full comparisons for the retry branch.
Both conclusions refer to the same initial machine and physical
executions. No condition on the outcome is needed to choose the
intermediate predicates or budgets.
