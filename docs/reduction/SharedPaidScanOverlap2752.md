# Excluding a Ready preparation that overlaps the paid scan

Let `a` be the time just after the paid scan query. Suppose the actual
execution from `a` through `u` contains no message queries. A candidate
Ready at time `r` has twelve ordinary preparation instructions, followed
by its message query. Thus if `a ≤ r + 12` and `r + 13 ≤ u`, its query
lies in the scan-free interval even when the Ready state itself precedes
`a`. There is no need to compare the two query values.

At `r + 12`, the exact state is `atHash` of the candidate. To obtain that
state globally, use the twelve `Steps` of `LogCap.call` as an empty
`TimedCalls` and transfer it from the unfinished candidate. The number of
steps is exactly twelve, so the global evaluated-execution split gives
this time directly. Split the global run at `a`, recovering that state
and its unfinished exit in the local execution with fuel `r + 12 - a`.
At this local time its checked ECALL issues the candidate message query
in one step. The call-list continuation lemma and monotonicity place
that query in the local list at `u - a`, contradicting its being off
message.

With a rejection at `u`, the same conclusion holds for `r ≤ u` under
`a ≤ r + 12`. If the query would occur after `u`, then both `r + 12` and
`r + 13` are at or after `u`. Their global block counts must agree,
by the ordinary rejection epilogue or by stability after exit. Ready's
one-block query makes the two counts different. If the candidate carries
no explicit unfinished premise, `ready_run_open` supplies it.

Now let the originating scan cut be `c`, so `a = c + 13`. Every
strictly later candidate `r > c` satisfies the overlapping preparation
inequality. At `r = c` the originating ready state has scan number `i`,
and `not_ready_succ` excludes the next scan number `i+1` there.
This supplies the left boundary needed before applying the exact HT
continuations or before bounding the physical first stop by a candidate.
