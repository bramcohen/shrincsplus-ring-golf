# Paid scan transitions and the next cut

This note isolates the trace-to-cut argument for RL-08. It applies to
physical traces with the sample hash fixed. The endpoint can be a ready
state, a rejection entry, a halted run, or a prefix beyond the fuel limit.

## Compression plateaux preserve the query list

For every oracle computation `p`, the sum of `Query.blocks` over
`Asked.calls h p` equals `Alias29.Contest.compBlocks h p`. Induct on the
computation. A pure return contributes zero. A query contributes its own
positive block count and the list and block count of the continuation at
`h q`. For a machine execution, `Riscv.execute_compressions` identifies
this sum with the evaluated run's compression count.

By `calls_execute_mono` the query list at fuel `T` is an initial segment
of the query list at fuel `u ≥ T`. If the block counts are equal, the
sum of the block counts of the appended list is zero. A nonempty
appended list would contribute at least its head's strictly positive
block count (`Query.blocks_pos`). Thus the two lists are equal, including
their order and repeated queries. In Lean, use the witness for
`List.IsPrefix`, `List.map_append` and `List.sum_append`, then split the
appended list into nil or cons and discharge the cons case with omega.

## Bound the required query list at a classified endpoint

Fix the data of `StepAt ... k`. Write `x = (m,g)` and let
`cutsG ... k = some (n,j)` and `cutsG ... (k+1) = some (n',j')`. Use the
following endpoint premise, with `T > n`:

* the run is open at `T` and its state satisfies
  `rdy ... (k+1) j` or `rdy ... (k+1) (j+1)`, or
* every fuel `u ≥ T` has the same compression count as `T`, or
* `T ≥ CYCLE_LIMIT`.

If `n' ≤ T`, monotonicity supplies the prefix inclusion straight away.
If `T < n'`, the ready alternative is impossible by `Cuts.next_le`,
since `T < n' < CYCLE_LIMIT`. The fuel-limit alternative is impossible by
`Cuts.cutAt_spec`. For the remaining alternative use the plateau argument
to get exact equality of the lists at `n'` and `T`.

Consequently it suffices to supply a list `qs` and a time `T` with the
endpoint premise, `callsG ... T = callsG ... n ++ qs`, and
`∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
q = scanQuery sub sk k x`. Split list membership at the appended list.
A proof of the suffix premise depending on the physical ready witness at
cut `k` suffices for `StepAt`, since `Cuts.cutAt_spec` supplies that
witness for every successful lookup.

Reaching `Cut (Ready z tree h mark) (k+1) (j+1)` via a traced
prefix gives this endpoint premise. On the ready branch apply the ready
alternative. On the rejection branch the state has PC `0x136c`, and
`runBlocks_eq_at_reject` supplies the plateau. An already halted execution
supplies the plateau by `runBlocks_stable`. The rejecting branch does
not require proving `Active (k+1) (j+1)` from the abstract successor
count. The latter can also be `j`. For example, at `k=0,j=14`,
`Active (k+1) j` holds and `Active (k+1) (j+1)` fails.

## Physical inputs to the endpoint theorem

The ordinary dispatch after the scan query has the two postconditions
proved by `ScanAt.tail`: `Cut` at count `j`, or `Pay` with the exact
paying state. Keep the singleton `TFixed` in `LogCap.scan`; this certifies
the actual query and the endpoint on both branches. For a returning
prefix, concatenate the trace at cut `k` (transport of the open run)
and the continuation using `TracePrefix.trans`. The existing
`fixed_of_trace_prefix` identifies the state and the list of executed
queries. The first query of the continuation is the scan query, so the
elapsed time is positive.

On the paying branch, `launch_with_decode` certifies the ordinary decode
and HT3 prelude with no queries. It gives the first HT2 request state and
its count table. The lower-row query proof must be paired with the same
report state used for the next physical handoff. The exact pipeline in
`SignLogLowerReturnResult2752.lowerReturnsOfRecords` keeps the builder
and search lists together, with `heapAllowed` at their concatenation.
At each layer the non-3 conclusion is the first component of
`permitted`. An application still needs the matching `Entry` and
`Launch` and the corresponding record bounds. The owner continuation
needs an equivalent physical list at the actual `Ring` state, including
the failure/return and success/finalization branches. The counted rows
and owner budgets on their own do not establish these tag facts.

The trace-to-cut theorem below this note's Lean implementation takes
the physical endpoint prefix and query facts as inputs. It discharges
the time and terminal cases uniformly, including when the first
eligible ready state occurs earlier than the witnessed endpoint.
