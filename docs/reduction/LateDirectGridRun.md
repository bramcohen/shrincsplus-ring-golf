# Repeated factors in the two continuation grids

## Approach

Compute the two arrival products by powers of repeated factors.
Choose a coefficient field of 13n+1 bits through block four and
5n+1 bits afterwards. The evaluator checks the product at (1,1)
against the field limit, and can return the marker if the check fails.

## Estimate

At each positive block the shared width is sixteen after block one.
The largest possible value of a single factor at (1,1) is at most
7,681 through block four. Afterwards it is at most 17. These are
strictly below 2^13 and 2^5. Run the
[check](scripts/late_direct_grid_run.py) for all widths and blocks.

## Proof

Each factor is one plus the sum of the two evaluation points times
the two weights. The lifted factor replaces both weights by their
maximum. At (1,0) this is bounded by the original factor at (1,1).
Each cohort has one distinguished factor if nonempty, followed by
repetitions of a unit-budget factor. At age one the first cohort is
a single band if there is any old mass, followed by the third band
on the remaining mass. At age two the third cohort always receives
the high tag. At all other ages both tags are used as supplied.
In every case the unmarked tail is a power of the old factor.
Thus replication turns into exponentiation and concatenation into
multiplication. This gives both evaluations needed for the low
and middle digit identities.
