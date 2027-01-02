# The first ready state after a classified paid trace

The trace-to-cut argument supplies an upper bound on the time of the
next cut. To carry the physical bank invariant through the recurrence,
we also need equality with the actual return state. The query list can
prove firstness even if its execution proof does not enumerate the PCs
at intermediate times.

## One query follows each ready state

Fix `x = (m,g)`, and write `L(t)` for its actual ordered query list at
fuel `t`. Let `q_i = scanQuery sub sk i x`. If the execution is open and
ready at index `i) and time `r`, then

```
L(r+13) = L(r) ++ [q_i].
```

Use the open execution prefix through `r` from
`SignerLog.HT3Clear.transported` with the false stop predicate.
At its endpoint, `LogCap.call` supplies the twelve ordinary
preparation steps and the physical `QueryAt` with input `q_i`.
Compose `ordinary_prefix` with the one-step hash prefix. The transfer
`fixed_of_trace_prefix` identifies the actual list for the
concatenation, and the local list is exactly the singleton.

## Exclude an intermediate ready state by list cancellation

Suppose a classified transition starts at time `n` and index `i`.
Let `T` be any fuel where `L(T) = L(n) ++ qs`, with every member of
`qs` either the seed, a query with first word different from 3, or
`q_i`. Suppose `n < r`, `r+13 ≤ T`, and the state at `r` is open and
ready at index `i+1` and any level. Initial segment monotonicity gives
lists `as, bs` with

```
L(r) = L(n) ++ as
L(T) = L(r+13) ++ bs.
```

Apply the singleton continuation and cancel the common initial list
`L(n)`. Therefore `qs = as ++ [q_(i+1)] ++ bs`. This proves membership
in the suffix without any assumption about whether that same query
already appeared in `L(n)`.

Readiness at index `i+1` gives `i+1 < 2^25`. Each member of the
classified suffix satisfies `Before z seed (i+1)`. For the current scan
query the witness is index `i`, using `scanQuery_eq_stream`. But
`scan_not_before'` excludes exactly `q_(i+1)` from this predicate.
Thus the proposed intermediate ready state is impossible.

## Firstness and the bank invariant

Suppose the transition has a witnessed open ready endpoint `u > n`
at index `i+1`, with payment count either `j` or `j+1`, and suppose its
suffix is classified through `u`. The first clause of `ready_clock`
gives equal compression counts at `u` and `u+12`. The plateau lemma in
PaidCutTrace2752 identifies their exact query lists. Apply the preceding
argument at `T = u+12`: every `n < r < u` satisfies `r+13 ≤ u+12`.
With `u < CYCLE_LIMIT`, `Cuts.next_at` now gives `u` as the least
eligible time. The actual payment count of this cut is the witnessed
one: two `Ready` facts at the same state give the same count by their
`ScanAt.paid` fields. Therefore any `BankFrom` proved at the endpoint
is a fact about the actual next-cut state.

When the endpoint is a halt or a rejection entry, the compression
plateau lets the same suffix classify the list at any later time.
For a candidate ready `r > n` take `T = max(u,r+13)`. The same argument
rules it out. There is then no next cut and no bank condition to
transport.

For composition across lower-layer, owner and scan boundaries, a
`Prefix` and a `TracePrefix` under any stop predicate can be replayed
under the false stop predicate. At fuel `n`, evaluating the two
prefix equations at continuation fuel zero fixes the endpoint, step
count and ordered query list. Apply `Issue.less_stops` with the false
predicate to this stopped run at fuel `n`, and rewrite its endpoint,
step count and list with those three equalities. The common false
predicate then permits ordinary concatenation across the boundaries.
