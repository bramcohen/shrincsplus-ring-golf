# Read the lower reports on the evaluated fresh run

Keep the paid `ScanAt`, selected place, decode, row request
and count table from the actual launch. At an open request
time `n`, apply `lower_supply` to these exact witnesses.
It gives a report state `u`, the typed `Report` and its count
table, and a `FixedSegment` with postcondition `Eq u`.
`FixedSegment.reach_after` gives a time `r ≥ n` on the same
evaluated run with the row's block bound. Either the run is
terminal at `r` or its state is exactly `u`. In the open
branch, transport `Report` and the table by that equality.
No identification of `r` with a chosen first stop follows
from `reach_after` alone.

If this evaluated report has tag one, `PathWindow.report`
gives the ordinary handoff to `Following`, with the same
decoded state. Replaying the ordinary segment in the
evaluated run gives the actual next request or owner ring
and no additional blocks. `handoff_tables` transports the
count table to that endpoint.

At a tag-zero or tag-four report, `lower_back` gives the
paid `Back` witness at `r`, with the original history
and indexed counters. Use `ready_at_first_stop_of_back`
once that report is known to be at or before an open
first scan-PC stop of the reached phase. This reduces the
report obligation to locating the report relative to the
stage boundaries. It keeps the three actual row requests
and the owner ring on the original trace. The causal
coupling and its cost and exceptional-mass estimates
remain separate from this deterministic transport.
