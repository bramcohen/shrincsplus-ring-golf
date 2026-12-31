# How much time can reordering recover?

For WB364 the two-slot weighted schedule takes 10148 time units.
Any reordering respecting the same dependencies, durations and memory
screen needs at least 10083. The most that reordering alone could
recover is 65 units. The three smaller-inventory plans all miss ten
hours when we distribute the TR6 body cost by the published weights.
This is conditional on that distribution. The weights are proxies.

## A certificate for idle capacity

Use the bundle graph in WholeBundles2752 at 424231ae0. Join two
distinct bundles if neither precedes the other by a path and the two
memory charges sum to at most the plan budget. Require every actual
overlap to be such a pair. In particular the argument charges each
bundle's memory throughout its processing, even during startup.
A policy using phase-specific memory can change the graph.

Let A and B be disjoint sets such that every possible partner of
any member of A belongs to B. Write w for duration summed over a set.
Then the idle capacity of two workers is at least w(A) − w(B).

Indeed, A cannot overlap itself. Each unit of A time either overlaps
a unit of B or forces at least one idle worker. Each B unit is used
at most once. Cutting at all start and end times proves this also for
unequal durations. Preemption does not invalidate this counting
argument if the same restrictions hold. With natural times after
clearing denominators the precise accounting lemma is

```lean
theorem pair_idle (a b paired solo idle total wall : Nat)
    (ha : a = paired + solo) (hb : paired ≤ b)
    (hs : solo ≤ idle) (hw : total + idle = 2 * wall) :
    total + a ≤ 2 * wall + b
```

Substitute ha, bound paired by b and solo by idle, then commute
summands and substitute hw. This avoids any truncated subtraction.

To find the sets, make left and right copies of the vertices.
Give the source-to-left and right-to-sink arcs their vertex durations.
Each allowed ordered pair has a left-to-right arc of capacity one
more than total work. After maximum flow let L and R be the indices
reachable on the respective sides in the residual graph. Such a
pair arc cannot saturate, so every neighbour of L lies in R.
Take A = L ∖ R and B = R ∖ L. If an A vertex had a neighbour in
L then by symmetry the A vertex itself would be in R. Hence all
its neighbours lie in B. Cancelling the intersection gives
w(A) − w(B) = w(L) − w(R). The residual cut has capacity
total − w(L) + w(R). The script checks the set condition and
the difference directly. Validity needs no optimality of the flow.

## Frozen schedule results

| Plan | Unit idle | Weighted work | Weighted idle lower bound | Integer wall lower bound | Supplied wall |
|---|---:|---:|---:|---:|---:|
| WB364 | 20 | 18091 | 2075 | 10083 | 10148 |
| WB377 | 21 | 18091 | 2018 | 10055 | 10131 |
| WB393 | 21 | 18091 | 2034 | 10063 | 10075 |
| WB376K | 70 | 20910 | 4843 | 12877 | 12930 |

For example, with equal durations in WB364 take the 22 bundles
8, 12, 13, 64, 65, 74, 75, 92, 93, 100–103, 136, 138, 139, 184,
185, 194, 195, 208 and 209. Their only possible partners belong
to {9, 137}. Thus at least 20 slots are idle even under equal work.

## TR6 sensitivity

Take 69580.09 CPU s at 517 launches from NonceTimeSplit2752
at 03b21c12e. Remove 517 × 9.40, leaving 64720.29 CPU s.
For a bundle of weight x charge 9.40 + 64720.29 x / 18091.
This gives an exact integer after multiplying by 1809100.
Do not charge any additional body or export work. The keep variant
uses a different inventory and is excluded.

| Plan | CPU s | Certified idle in scaled units | Wall floor in seconds, rounded down |
|---|---:|---:|---:|
| WB364 | 68141.89 | 13769570975 | 37876 |
| WB377 | 68264.09 | 13417670862 | 37840 |
| WB393 | 68414.49 | 13521223326 | 37944 |

For each row add the idle term divided by 1809100 to CPU time and
halve. Assigning cheaper bodies to the bundles with few partners,
changing grouping or revising memory charges requires recomputation.
There is no measured CPU, byte or security saving from this test.

Run `python3 -I -B docs/reduction/scripts/PairIdle2752.py STEM`
on the four WholeBundles outputs STEM.364.tsv, STEM.377.tsv,
STEM.393.tsv and STEM.376.tsv. The script verifies the hashes,
the supplied weighted schedule and the cut inequalities.
