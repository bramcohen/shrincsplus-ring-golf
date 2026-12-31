# How often can one wide aggregate be reused?

Keep rowSum as the baseline. W21.109 at 060b80020 deserves a
paired trial only if W17.BP2 advances. The arithmetic can reuse a
single expansion many times. The evaluation cost depends on how
often Lean actually does so.

## Counting rule

At 3ebc95883 let D(e,c) be aggD (c % 7) (c / 7) e.
For each (e,c,m) record the greatest g with a positive coefficient
at 129m+g, or −1 for an empty block. Separately record (M,e)
when some column at M has a positive coefficient outside the
exception (M,g) = (3,0). The latter is exactly the gapListN
nonempty test. All coefficients are below 2^50, so the 21-column
sum cannot carry in width 72. Do not exclude (3,0) in D itself.

An attempted expansion has a recorded (M,e) and i ≤ M. Its
gapFactor is nonzero precisely when the greatest recorded gap at
(e,c,M−i) is at least i. Indeed sliceN keeps exactly fields i
through 128 of this block, and the final shift preserves nonzero.
The reversed erasure vector has positive mass. This counts live
inputs before rowN's final truncation. The product handles both
g ≤ d and g > d.

Run scripts/BinSharing2752.py with python3 -I -B and the same
directory as FrontCap2752. Include all seven AggData sources in
src. The script checks front.tsv and Git blob identities.

| Indices | Attempts | Live | Candidate g on live inputs | Live groups by (i,e,c) | Min / median / max per live group |
|---|---:|---:|---:|---:|---:|
| 0–33 | 35280 | 13022 | 1535990 | 955 | 1 / 13 / 32 |
| 0–29 | 34881 | 12942 | 1528095 | 900 | 2 / 14 / 32 |
| 4 | 1827 | 638 | 79750 | 30 | 9 / 23.5 / 28 |

Across all 34 indices, grouping only by (e,c) gives 30 live
groups, minimum 183, median 482.5 and maximum 528. Charge each
evaluation of encB by the number of input pairs it must encode.
These are counts of leaves with data, excluding tree overhead,
empty leaves and arithmetic on the large integers.

| Indices | One per (e,c) | One per (i,e,c) | One per attempt |
|---|---:|---:|---:|
| 0–33 | 13680 | 457184 | 7844608 |
| 0–29 | 13680 | 410400 | 7738571 |
| 4 | 13680 | 13680 | 402464 |

A zero test on gapFactor comes **after** expansion. Counting
only live rows would understate unshared work at i = 4 by
402464 − 338335 = 64129 input pairs. An empty-list test on D
can precede encB, since encB_eq and encW give zero on [].
This also avoids the depth-12 recursion on empty aggregates.

## Trial decision

At the hypothetical 200 μs advantage per live input, i = 4
allows 127.6 ms total incremental overhead per traversal, or
4.25 ms per nonempty aggregate on average if nothing else is
charged. Across 34 indices the corresponding ceiling is 2.6044 s.
To keep the proposed 60 s saving over 30 traversals the allowance
falls to 604.4 ms per traversal including all other costs. At
457184 input pairs that is about 1.32 μs per pair. These are
break-even limits under the assumed price, not timings.

Group by (e,c) within i and pass one wide argument into the
map over M. A let binding alone gives no timing guarantee.
Compare BinsData4 and one consuming main proof with identical
inputs, checks and driver, changing only the column computation.
Include construction of the wide words, the reversed factor and
the conversion theorem in the comparison. Check identical output
and axiom reports, CPU and peak memory. Require a reduction on the
consumer path before extrapolating. This is a sensitivity analysis
of W21.109 and adds no separate credit.
