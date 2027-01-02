# Use a fixed native entry and keep timed requests in the finite domain

Take the exact cylinder of a reached shared-stage observation, with a
representative `g₀`. Any assignment in the cylinder is reached and has
that same observation. The stage clock and the complete execution result
at entry agree with the representative, by observation determinism.
Therefore the raw local continuation starts at one fixed machine state.
This uses the actual scheduled time, independently of the native prefix
witness used to bound that time.

Refine that cylinder by a realized builder transcript. It is still a
subcylinder of the original observation, so the common entry state and
clock persist. The timed builder proof at the representative supplies an
unfinished local execution after a fixed number of steps. The transcript
agreement replays this exact local execution on every assignment in the
refinement. Splitting the global run at its unfinished entry lifts the
same local builder execution to the global clock. Its endpoint state,
elapsed counters and compression delta are fixed across the refinement.

For any timed local segment starting in the actual run and ending open,
its endpoint is before the cycle limit under installed termination:
otherwise backward persistence would make the run open at the limit.
Each local request therefore occurs in the global trace by that limit.
Split the original oracle computation at the open entry, use the local
request-list equality, and extend the trace by monotonicity. The existing
signing footprint cover now gives membership in the finite domain for
all requests in the segment. This works for unobserved queries as well
as those already fixed by the cylinder. In particular the ordinal
interface need not postulate global inclusion of every syntactically
possible one-block packet.
