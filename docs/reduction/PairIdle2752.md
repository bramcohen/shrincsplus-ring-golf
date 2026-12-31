# How much time can reordering recover?

**Scalar memory screen failed.** At 007627568d the queue lead
reported interpreter memory exceptions under `lean -M 16000`
for ScalarCellsC after 1,603 user s and ScalarCellsE after 1,402
user s. Both unsplit modules remain blocked pending measured W11
replacements. The older timing figures below retain their historical
meaning. See [the affected bundles](ScalarScreen2752.md).

**Peak inputs superseded.** Historical Product observations exceed
the memory estimates used here. All intervals below describe
the supplied model only. Recheck memory on the actual rewritten
sources before using any order as evidence of feasibility.

## Current result with updated memory evidence

All three WholeFresh plans miss ten hours in the proportional
model. WholeFresh2752 at 0e1231541 adds 710 observations. Its
revised peak sums disqualify WB360 and WB378. All WB results
below are conditional checks of superseded inputs only. See the
WholePacked section below for newer schedules and their reserve test.

Use `python3 -I -B docs/reduction/scripts/PairIdle2752.py --fresh STEM`
on the WholeFresh schedules with suffixes .364.tsv, .384.tsv and
.416.tsv. Keep the paired-memory limits at 20.875, 20.5 and 20 GiB
respectively. Use 18272 for the weight sum and 1827200 for the
integer scale in the proof below. Hold total body work fixed when
changing the number of launches, at 69204.22 − 364 × 9.40 for WTF6
or 80511.60 − 364 × 9.40 for WTF7. This assumption ignores any
changes in body costs caused by repartitioning.

| Plan | Weighted lower / supplied | WTF6 CPU s | WTF6 wall s | WTF7 wall s | Constructive through CPU s | Impossible from CPU s |
|---|---:|---:|---:|---:|---:|---:|
| WF364 | 9606 / 9610 | 69204.22 | 36339–36356 | 42283–42303 | 68528.10 | 68558.61 |
| WF384 | 9609 / 9663 | 69392.22 | 36455–36660 | 42401–42640 | 68145.70 | 68526.26 |
| WF416 | 9852 / 9980 | 69693.02 | 37525–38017 | 43622–44193 | 66000.77 | 66862.98 |

For WF364 the best possible price under the cut test is at most
68558.60 CPU s. Thus WTF6 needs at least 645.62 CPU s removed,
and 676.12 s removed suffices for the ordered recurrence under the
same proportional pricing before extra work. These are thresholds
for uniform repricing. Removing work in particular bundles can
change the ratios, the deficit and the critical path.

## Fixed screen comparison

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

## Split tables change the answer

Supply a second stem for the two WholeShards2752 outputs at
d1f75214f, with suffixes .360.tsv and .378.tsv. These plans
repartition six tables. For the same TR6 sensitivity use weight
sum 18111 in place of 18091 and scale 1811100. The bounds below
round outwards to whole seconds. The last column gives a necessary
active memory budget in bytes to finish strictly before 36000 s.

| Plan | Weighted wall lower | Weighted wall supplied | TR6 CPU s | TR6 wall interval | Necessary bytes |
|---|---:|---:|---:|---:|---:|
| WB360 | 9421 | 9424 | 68104.29 | 35377–35388 | 22412054528 |
| WB378 | 9422 | 9518 | 68273.49 | 35472–35837 | 22010077184 |

The upper endpoints are constructive at the original active limits
20.875 and 20.5 GiB respectively. Index bundles by increasing
original start. For each, set its new start to the maximum new finish
among bundles that ended at or before its original start, taking zero
for an empty maximum. Add the new duration to obtain its finish.
This preserves every ordered disjoint pair by induction, hence
every dependency. New simultaneous bundles must have pairwise
intersecting original half-open intervals. Their latest original
start lies in all of them. The original schedule therefore contained
them simultaneously, so the new schedule respects both the worker
count and the same memory screen. The two maximum finishes in
scaled units are 64090831176 and 64903493982.

For the necessary budget restrict each partner set by the proposed
active limit. Raising that limit only adds pairs, so the maximum
flow cannot decrease and the cut deficit cannot increase. Search
the sorted distinct pair sums for the first at which work plus
deficit is strictly below twice the deadline. A smaller budget
fails the cut test. This is a necessary condition only. In particular
at 20 GiB the respective scaled deficits 121934183721 and
122171118057 force at least 67715 and 67865 seconds. Keeping
4 GiB for the host thus rules out these *fixed* plans under this
model. Changing the partition calls for a fresh screen.

The model omits unpriced work and assumes the body distribution
above. WB360 leaves less than 623 wall seconds even at the lower
bound. The empirical TR7 estimate already exceeds 72000 CPU s.

## How much CPU can fit?

Vary total CPU in increments of 0.01 s while holding 9.40 s
per launch fixed. For n bundles with total price c in hundredths
of a second, give weight x the scaled duration

    940 × 18111 + (c − 940n) × x.

This is a sensitivity analysis. In particular the direct timing
of a bundle could differ even if its total work estimate is right.

| Plan | Constructive through CPU s | Impossible from CPU s |
|---|---:|---:|
| WB360 | 69280.82 | 69301.82 |
| WB378 | 68584.59 | 69286.82 |

The two tests are monotone. Earlier finishes follow inductively
when durations decrease in the ordered recurrence. For a fixed
certificate A,B the doubled wall lower bound is total + w(A)
− w(B). The duration coefficients are 2 on A, 0 on B and 1
elsewhere. They are nonnegative, even when the maximizing sets
change. Thus binary search with a strict ten-hour deadline is
valid for both tests. On WB360 the constructive boundary has
scaled finish 65199593048 below 65199600000. At 69301.82 CPU s
the doubled lower bound 130399216204 exceeds 130399200000.
The unresolved interval spans less than 21 CPU seconds between
the last constructive and last cut-feasible prices. Neither
threshold licenses omission of extra work.

Here are the same bounds applied to WT6–7 in WholeTime2752 at
e05ab6760 and TR8–10 in NonceTimeRefresh2752 at 5c497794a with the
WB360 plan. The latter rows include the selected section 6 cuts
once. All wall intervals round outwards in seconds.

| Inventory | CPU s | Wall interval |
|---|---:|---:|
| WT6 | 67676.08 | 35154–35165 |
| WT7 | 76768.17 | 39883–39897 |
| TR8 C56 | 70663.41 | 36708–36720 |
| TR8 C60 | 71766.52 | 37282–37294 |
| TR9 C56 | 70374.33 | 36557–36570 |
| TR9 C60 | 71477.44 | 37131–37144 |
| TR10 C56 | 67766.11 | 35201–35212 |
| TR10 C60 | 68869.22 | 35774–35786 |

## Projected packing with a 4 GiB host reserve

Use `--packed STEM` with WPP.378.tsv and WPP.384.tsv from
WholePacked2752 at f3fee26a5, supplying the common stem WPP.
These are different partitions from the WF plans. WPP378
requires the PC source projection. Both use the refreshed
observations, projected byte charges, original weights and
20 GiB active budget. Transferring the same WTF6 body estimate
unchanged tests just the scheduling effect. This is a conditional
sensitivity, excluding any added implementation work.

| Plan | CPU s | Certified wall interval s | Necessary active B | Scheduled peak B |
|---|---:|---:|---:|---:|
| WPP378 | 69335.82 | 35038–35893 | 21468332032 | 21474172928 |
| WPP384 | 69392.22 | 35067–35834 | 21467189248 | 21474340864 |

For both plans the cut isolates five bundles of total weight 193.
They have no partner even at the full budget. The indices are 123,
126, 156, 215 and either 332 or 340 respectively. Charging launches
and proportional work gives 1355482966 scaled idle units. The
ordered recurrence gives the displayed upper endpoints. The
empirical WTF7 substitution exceeds the CPU budget in both cases.

A uniform underestimate of only 8 MiB in the combined active charge
of each **pair** defeats both fixed plans under the flat model.
Indeed, reserve this extra amount for pairs, leaving 21466447872 B.
This is below both necessary budgets above. The argument does not
require charging the extra amount to any singleton. A singleton
may still run alone. It suffices to delete pairs whose total plus
the reserve exceeds 20 GiB and apply the same cut test. Even
arbitrary reordering then fails. The current orders themselves
have only 663552 and 495616 B spare respectively. Validation of
the additive memory estimate matters more here than the choice
between the two dispatch orders.

The direct cut test at that reserve gives lower bounds of
36905.92 and 36337.79 wall seconds respectively (rounded down).
