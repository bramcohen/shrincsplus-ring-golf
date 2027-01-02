# The stopped local program has exactly the scheduled stage tape

Consider a fixed starting state, a state predicate `P`, raw horizon `K`,
and a time `d ≤ K`. Suppose the raw execution is unfinished and outside
`P` at every time below `d`. At `d`, suppose either the horizon is used,
the raw execution is closed, or the state satisfies `P`. The queries of
`selfRunUntil P K` are exactly the raw query list at fuel `d`.

Induct on `d`. At zero, the horizon case has no requests, a closed raw
execution is impossible, and `P` stops the local program immediately.
For a positive time the start is outside `P`. A valid HASH or ordinary
step agrees in both executions. Remove that step, use the matching raw
continuation (the charge changes neither state nor exit), and apply the
induction hypothesis. A native stuck or halting state asks no queries
at any remaining fuel, which independently gives equality in that case.
In particular, a halt can change the exact number of ordinary steps
represented by the two executions without changing their request list.

Now fix an open scheduled shared-stage entry at time `a` below the cycle
limit, and freeze its context as supplied by the stage observation.
The local predicate `P` is the disjunction of the scheduled `Next` and
its two successor cuts, read with that same context. Run the fixed local
program with horizon `CYCLE_LIMIT - a`. The first scheduled stop `b`
exists and is at most the cycle limit because the fuel test is a stop.
At any earlier time from `a` the schedule is unfinished and outside `P`.
The raw split at `a` transfers those facts to the local run. At `b` the
local execution either uses its horizon, has closed, or satisfies `P`.
Apply the preceding lemma with `d = b-a`. This identifies one oracle
program for the causal request driver whose ordered raw queries are
exactly the queries charged to the scheduled stage, including repeats.
