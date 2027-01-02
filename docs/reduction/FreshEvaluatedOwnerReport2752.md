# Retain the installed owner report on the evaluated run

The keyed top witness at `treeK sk x` and `markK sk x` gives
the exact packed boot segment consumed by `Reserve.WalkAtTop`.
Use `installed_owner_walk` on this witness before applying
`OwnerStart.owner`, which would compose away the report.
The resulting `OwnerStart.Walk` uses the same tree, mark,
hash, original history and paid decode as the fresh cost trace.

Starting from the evaluated owner ring, retain `OwnerStart.Source`
from the live scan, paid launch and three lower handoffs.
`OwnerStart.physical_tight` produces the typed `Start` and
`OwnerStart.Walk` leads to `Returned`. Compose those two segments
without `OwnerStart.close`. `FixedSegment.reach_after` gives a
later time on the actual run, with at most 2,746,229 additional
compressions. It is terminal or open at a `Returned` state.
On the selected branch the returned witness satisfies the owner
pass test directly. On the miss branch `Retry.back` gives the
typed `Back` and the status is zero or four. The proof that the
returned time lies before an open first scan return remains a
separate physical ordering claim.

Whole-run termination is available on the same finite samples.
Use `SignerLog.sub_eq` to specialize `installed_walk_termination`
to the signer. Unfold `Submission.run` and project the cycles
of the evaluated `execute` at `CYCLE_LIMIT`. An unfinished
execution would spend at least `CYCLE_LIMIT` cycles by
`execute_unfinished_steps_le`, contradicting the strict bound.
This supplies the termination argument of the first-hit scan
and cylinder constructions independently of the fresh price.
