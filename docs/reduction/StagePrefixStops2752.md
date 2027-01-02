# CERT.3.2.6.C — stage cylinder stopping premises

A member of a revealed-answer cylinder reproduces all
executions through the reference endpoint. The proof of
each HT fiber already establishes this for every fuel
n up to that endpoint. This is the evidence required
at a first hit. An equality of two endpoint executions
alone cannot identify their first hit times.

For the scan use the installed clock directly. Define
the bounded scan time as min(CYCLE_LIMIT, cutTime+13).
On a live run that is terminal at CYCLE_LIMIT this is
exactly cutTime+13 by installed_scan_read_fits, and its
read history contains the scan coordinate by
installed_scan_read_at. In the cylinder proofs, fix a
reference live trace. The scan formula gives cutTime ≤
tScan. Replaying the reference observations through
the fiber endpoint therefore lets cuts_agree_of_runAt
recover the same live cut time and level for the other
trace. The scan formula then gives equality of the
scan times on these two traces. This uses no stopping
condition for scan endpoints and accommodates coincident
endpoint states of different runs.

For each subsequent time, state the stopping premise
in terms of the already shared preceding start and
the full execution prefix through the reference hit.
For HT2 this preceding time is tScan, for HT1 it is
tHT2, and for HT0 it is tHT1. Constrain the comparisons
to the same keyed cylinder, where fixed external data
are available for a physical hit predicate. In each
fiber proof the previously recovered times agree, and
the full prefix required for the next comparison is
obtained by restricting the existing replay to that
time. The future outcome predicates are unnecessary
for recovering these times.

When such a time is implemented as the first hit of a
local predicate after the preceding time, apply
Chain.firstAfter_eq_of_prefix with the common start.
For a hit that may be absent through the global bound,
apply the same reasoning to a predicate that is always
true at the global bound, with that endpoint marking
exhausted fuel. The completed-success and
completed-failure decisions still need separate
certificates. The revised premises describe what the
installed first-hit witnesses must establish.
