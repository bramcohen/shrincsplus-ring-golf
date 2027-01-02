# RL-16. Installed setup for the keyed segment trace

For any finite D, sk and sample x = (m,g), use treeK sk and markK sk.
Write h = extend D ∅ g. The goal is SetupTrace images2752 sk
KeygenTie.plan for the segment trace, independently of its inner
field, and hence for the traceOfMsg of onTables sk (treeF sk) (markF sk).
No premise about termination or coverage is needed for setup.

## From ordered calls to a fixed segment

Given LivePath from s to t of length n, Prefix for the same steps
with any stop predicate, and TracePrefix with ordered calls qs,
a postcondition true at t is attained by a FixedSegment from s with
block bound listBlocks qs and some ordinary budget. Induct on the
live path generalizing qs. At zero trace.zero gives the empty list
and FixedSegment.next suffices. Otherwise pref.split gives the
nonstop fact. Cancel the ordinary or hash singleton in both prefixes.
For an ordinary step the remaining list is unchanged. Prepend the
one ordinary step to the induction witness and add its ordinary
cost. For a hash the list is hashInput s cons the remaining calls.
The hash constructor adds exactly its head block count and follows
the evaluated answer. Repeated queries are counted repeatedly.

Apply top_call_trace, identifying the return state with treeK by
keyed_top_state and the mark by markK_eq. Its packed postcondition
is precisely the input of top_exit. Bind that one-block tail and
prepend the four ordinary entry steps. The resulting FixedSegment
starts at the sign initial state, has postcondition readyOf at 0,0,
and block bound listBlocks (calls h (topTree sk)) + 1. The calls
identity compBlocks_eq_listBlocks and root_blocks_eq_listBlocks
give the builder 380723 plus the actual fullPass list plus one.
Narrowing the root pair changes no block count by compBlocks_map.

## From reach to the first cut

Apply FixedSegment.reach to obtain a time k and a block bound there.
If CYCLE_LIMIT ≤ k, monotonicity bounds the whole evaluated run.
If k is earlier and the execution has exited, terminal stability
also bounds the whole run. The fee at zero never exceeds that
whole-run count because a found cut is strictly before the limit.
In the remaining case k is earlier, unfinished and ready at 0,0.
It is a witness in cutAt 0, so Nat.find_min' bounds the actual
first cut by k. At this cut status is some 0 by the two numerical
guards. Hence monotonicity gives the fee bound in this case too.
The definition of cutAt 0 also proves the initial status dichotomy
even if there is no such time.

Use setupTrace_of_segments with constant builder and exit bounds
380723 and 1, scanQs the exact fullPass list, trace_guard for every
live index and dominates_7_8_3_5 at the terminal index. These
witnesses all use one keyed run. Fee and live status of the message
trace agree definitionally at (m,g), so its actual aggregate inner
field can be used unchanged. Feed this setup into sign_price_on_tables
to remove that premise at this specific keyed choice.
