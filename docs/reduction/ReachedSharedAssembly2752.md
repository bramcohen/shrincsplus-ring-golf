# The remaining premises of the installed shared replay

Use the conditional `FreshCut.ReachedTail` interface of
`SignLogCapMomentReachedStops2752`. Its terminal quote is 1.
The shared sheet uses the larger rational allowance `priceQ 154`.
For all stages, the success multipliers `sharedBackA` are
nonnegative. Therefore the backward recurrence is monotone in its
terminal quote: hold `v`, `A` and `f` fixed, and induct on
`N-n`. At a terminal index the desired inequality is the order
of the terminal quotes. At a live index multiply the induction
inequality by `A n` and add the identical `f n * v`.
Since `1 ≤ R^154 ≤ priceQ 154`, the recurrence with terminal
quote 1 is bounded by the exact value from `sharedBack_eq_aff`.

Take the physical pass schedule `sharedNext` and last stage
`s.val`. Reach of the index `s.val+1` includes the pass at index
`s.val`. By the definition of `PassC`, the endpoint of that
pass satisfies `sharedNext`. Its last-stage branch is
`Issue.Opening.Typed`, giving the terminal state premise of
`ReachedTail` directly. The other bookkeeping premises are
the nonnegative coefficients of the shared sheet and the
backward comparison above.

It follows that a `ReachedTail` can be built from precisely
three conditional inputs along the installed schedule:

1. At a reached failed endpoint of the final paid level, there
   is no Ready state at the unchanged level.
2. At each reached stage and each observation, the expectation
   of the weighted pass indicator is bounded by `sharedBackA`
   times the reached observation mass.
3. The corresponding fail indicator is bounded by
   `sharedBackF` times that mass.

For the last two inputs, a witnessed reached observation class
is a coordinate cylinder by `shared_stage_cylinder`, and an
unwitnessed one contributes zero. One can therefore prove them
against the cylinder obtained from the actual run, without
supplying a separate observation partition or adjusting the
terminal price.
