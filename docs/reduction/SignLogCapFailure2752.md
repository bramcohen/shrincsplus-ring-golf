# Capped failure continuation at 2,752

## Approach

Start at a failure handler with the already incremented index
and paid count in the stack. Use the existing write theorem and
the capped retry continuation.

## Estimate

The handler costs at most thirteen ordinary cycles. Retry through
the guard costs at most thirty-seven. The combined bound is fifty
ordinary cycles with no additional hash.

## Proof

History length equals the old paid count, strictly below fifteen,
so the twenty-six-entry log has room. The write footprint lies in
[0x58000,0x70000). The stack counters, retained path, constants,
seed, message, pads and root quotients lie outside. The new history has length j+1 and
the same order bound relative to i+1. The retry lemma handles the
slot limit and the weighted counter limit.
