# RL-17. Physical skip fee and next level

Fix any installed trace tree, mark, sample, live i at j, and skip
at that cut. Write n for its cut time and B for runBlocks. No
termination hypothesis is needed. All claims below concern the
same evaluated execution, including extensions beyond CYCLE_LIMIT.

## The first return cannot be hidden

For any unfinished ready state at time r, the scan call gives

    B(r+12) = B(r),     B(r+13) = B(r)+1.

The first identity uses the twelve ordinary prep steps. The second
uses Call.execute at zero remaining fuel. Split execution at r in
both cases. This holds for arbitrary ready states, independently
of which ones the cut recursion finds.

Suppose a later endpoint u is either unfinished and ready at
(i+1,j), or exited, and B(u) ≤ B(n)+1. In both cases B(u+12) = B(u)
by prep or terminal stability. If n < r < u were unfinished and
ready at either candidate next level, monotonicity would give

    B(n)+1 = B(n+13) ≤ B(r+12) = B(r)
    B(r)+1 = B(r+13) ≤ B(u+12) = B(u) ≤ B(n)+1.

This is impossible. In particular the proof does not have to
enumerate intermediate program counters of the history routine.

## Obtaining the endpoint

Use fsAt_scanAt at the live cut. kind_skip turns skip into a none
selection, so CapIssue.dispatch cannot take its payment alternative.
Prepend the one-block scan call to the ordinary dispatch steps via
TFixed as in LogCap.scan. A Cut at (i+1,j) either gives Ready there
or the reject PC. Bind the reject segment at zero additional blocks
in the latter case. Apply FixedSegment.reach_after at n to get u
with the required bound and disjunction. It is strictly later
because n is open and a single state cannot be ready at i and
i+1. Its register x25 would encode both, while i < 2^25.

## Consequence for the trace

If the endpoint is ready and u < CYCLE_LIMIT, the exclusion above
shows that Nat.find in cutAt (i+1) returns u. The test for the old
level is true there and the active guard holds, so the new live
status is some j and the fee is B(u). If u is at or beyond the
limit, there is no earlier candidate and the fee is B(CYCLE_LIMIT),
at most B(u). If u is an exit before the limit, no candidate at
or beyond u can be open by terminal stability. Again the status
is none and the final block count is B(u). By feeAt_live and
feeAt_succ_cut this proves exactly the two stepSkip conjuncts
in the live replay adapter, with no input from any paid stage.
