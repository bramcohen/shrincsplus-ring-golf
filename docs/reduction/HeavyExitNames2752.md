# Central exit names under the physical peak

For block b take E(b) to be the union, over i < 4, of the labels
central at 4b+i and absent at the next step. Its cardinality is at
most the sum of the four difference cardinalities, namely departures.
No disjointness assumption on releases is needed. By adjusted_eq,
subtracting the first-block credit for k = 0 bounds this count by
the physical peak. Thus every upper endpoint e for the peak supplies
the adjusted limit in release_budget.

When a last central release is at t+1 and t/4 = b, use i = t%4
to exhibit membership in this union. The central equality at t
also supplies central_release, even without using the inequality
at the next step. Apply this only to central releases. An immediate
near exit has a separate allowance and need not belong to E(b).
