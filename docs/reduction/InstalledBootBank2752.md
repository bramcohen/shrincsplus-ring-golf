# The retained bank at the first keyed scan cut

The bank used by the physical paid launch comes from the actual
top return and boot. It can be carried at cut zero without assuming a
bank at an abstract ready state.

## Match the top return with the keyed tree

In `BootProof.TopAgreement.returned`, the existing proof identifies
its returned state with the state of `topCall sk m` under the
sample hash. Keep that equation in an exact variant and recover the
old theorem by projection. Then `keyed_top_state` identifies the
returned state with `treeK sk x`. The selected roots identify
`markK sk x` with their mark by `markK_eq`. Apply
`BootProof.Returned.arrivedKept` to this returned record. It
supplies `ScanKept` at index and count zero with empty history,
plus the installed `Started` and `OwnerStartup` witnesses,
at the physical `startup` state.

## The first ready time is the witnessed boot endpoint

Factor the existing `entryGap_installed` prefix construction to
return the boot witness explicitly. On any live sample it supplies
roots, a fuel `T`, an open ready state at index and count zero, and
a proof that all calls through `T` are the seed or have first word
different from three. No additional readiness is assumed. If
`T < CYCLE_LIMIT`, evaluate the pre-resume boot-stop prefix at
`CYCLE_LIMIT` using `Prefix.finish`. This gives its exact state
and elapsed count in `bothRun sk m`; `startup_eq_first` and the
same 33-step resume identify the fixed-fuel state at `T) with
`startup sk m`.

For a concrete cut `0) at time `n`, its specification gives count
zero, openness and readiness, and hence a live sample. The witnessed
ready `T) gives `n ≤ T) by minimality when `T) is within fuel,
and by `n < CYCLE_LIMIT) otherwise. Suppose `n < T). The first
clause of `ready_clock` lets us extend the classified prefix through
`T+12` without changing its query list, by the compression plateau
lemma. Since `n+13 ≤ T+12`, `callsG_append_scan` shows that the
query for index zero is in the classified list. But a seed or a
query with first word different from three satisfies `Before z
seed 0`; `scan_not_before'` excludes the index-zero query. This
contradiction proves `n = T). In particular `T) is within fuel,
so the equality with `startup) transfers the full boot witness
and bank to the actual cut state.

Projecting the same classified boot prefix gives the old entry-gap
statement, including on a sample with no cut zero where the
implication is vacuous. The bank and the richer readiness are
needed only when a cut lookup succeeds.
