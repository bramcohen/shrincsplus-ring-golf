# Required peak reduction before import changes can rescue WPT670

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.I4 | 2 | astra-w22 | high | Six-job threshold test for I3 | 0 | 0 | 0 incremental |

Use the fixed Trim.670 partition and the additive screen in
WholeIsolated2752 at b5249597a. This is a conditional exclusion,
not a claim that real builds must consume the screened memory.
The duration inputs are flat C56 or C60. The first pilot should
measure the **sum** of peak reductions on a critical pair.

## Pair test

For distinct jobs i,j eliminate both orders of transitive
dependence as in WholeIsolated. Let e(i) be one if a path from
i reaches any I3 entry and zero otherwise. Assume per-job
reductions from the screen bounded above by e(i)·d bytes. Write
P for the old projected peaks and M=20·2^30. A necessary
condition to overlap is

    P(i) + P(j) ≤ M + (e(i)+e(j))·d.

For positive denominator take the ceiling of the nonnegative
excess divided by e(i)+e(j). If both flags are zero keep the
pair only if its unmodified charge fits. Minimize d over all
remaining partners. Below that threshold i is necessarily
alone under this rule. For unequal reductions the exact test
instead requires their sum to cover the excess. This is a
one-way implication and leaves admission timing unresolved.

| Witness | First possible partner | Minimum common d in B |
|---|---|---:|
| B203 FullLowShape5 | B192 | 507656192 |
| B198 FullLowShape4 | B192 | 826611712 |
| B176 TopAllowanceCheck | B192 | 1920997376 |
| B231 ScalarCellsB | B370 | 2378516480 |
| B230 ScalarCellsA | B370 | 2380351488 |
| B228 ScalarCellsD | B370 | 3120703488 |

B000, B002 and B006 are the only unaffected jobs on the
external graph of NonceTimeExternal2752 at 0a92e9c62.
For B198 plus B192 the required sum is 1653223424 B.
For B231 plus B370 it is 4757032960 B. A test on only
small unrelated modules cannot settle either condition.

## Wall consequence

Start with the six durations in WholeLimit and WholeIsolated,
including one 9.40 s launch each. At saving h seconds on each
of 667 affected launches, total work is 66938.995204−667h
plus 1103.107256 for C60. Charge each still isolated witness
its own duration less h as additional idle worker time. Their
time intervals are disjoint, so work plus idle is a lower bound
on twice the wall duration. Remove all idle charges immediately
at their respective thresholds, an optimistic relaxation.

| Model | h | First d not excluded by the six | Wall room at that d |
|---|---:|---:|---:|
| C56 | 0 | 826611712 | 183.54 s |
| C56 | 0.53 | 507656192 | 18.34 s |
| C60 | 0 | 2378516480 | 395.48 s |
| C60 | 0.53 | 2378516480 | 572.76 s |

These are maximum margins before other idle time and replay.
At 507656192 B only one job can partner B203. Meeting that
threshold alone gives no guarantee of a sufficiently long
overlap. Even granting the 2734972928 B median RSS contrast
from I3 uniformly leaves ScalarCellsD isolated. Do not lower
the reserve or book any savings on these assumptions.

Run `python3 -I -B docs/reduction/scripts/NonceTimeRelief2752.py Trim.670.tsv needed2`
with the frozen I3 inputs. It verifies both digests and reports
the number of possible partners for each witness at seven
hypothetical relief levels. Recompute on every new graph.
