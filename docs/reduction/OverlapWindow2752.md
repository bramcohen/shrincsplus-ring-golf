# How much of one long job can its partners cover?

**Scalar memory screen failed.** At 007627568d the queue lead
reported interpreter memory exceptions under `lean -M 16000`
for ScalarCellsC after 1,603 user s and ScalarCellsE after 1,402
user s. Both unsplit modules remain blocked pending measured W11
replacements. The older timing figures below retain their historical
meaning. See [the affected bundles](ScalarScreen2752.md).

On Trim.670, assuming flat C56 and no unplaced work inside the
partner sets below, a ten-hour run needs at least **829374464 B**
peak relief per process as a common ceiling without time credit,
or **753221632 B** with the full I3 credit. The statements below
also quantify what must be placed on partners to evade these
tests. None of these reductions has been measured.

## Why the earlier thresholds differ

NonceTimeRelief2752 at 5033f80ec counts six potential solo jobs.
WholeExternal2752 at 932f40e92 tests all jobs. At 507656192 B
the latter also sees B063, TopAllowanceRows, as isolated.
With the 0.53 s launch credit its duration is 140.01 s, more
than twice the former test's 18.34 s wall margin. Both results
are necessary conditions. The all-job test still allows a job's
entire duration to overlap as soon as one partner is possible.

## A stronger cut for uninterrupted execution

Let j run continuously on one of two workers. Form P from the jobs
incomparable to j whose peak sum with j is at most the memory cap
after relief. In P write a ≺ b when a strict dependency path
from a to b passes through a job k outside P. This relation is
transitive by concatenation and irreflexive by acyclicity.
Positive-duration overlaps with j form an antichain for ≺.

Indeed, if a and b both overlap j and a ≺ b, the interval of k
lies after a finishes and before b starts. Hence k runs entirely
inside j. Every duration includes a positive launch cost. The job
k cannot equal j since a and b are incomparable to j. Thus k must
belong to P, a contradiction. This argument needs the single
uninterrupted run of j. An arbitrary sequence of fragments would
invalidate it.

Partition P into chains for ≺. At most one member per chain can
contribute. Total overlap is at most the sum C of the longest
base duration in each chain plus any additional work X placed
in P. All other isolated jobs are disjoint from j. If S is their
total base duration, w the base duration of j and T the **whole**
work including unplaced costs, then

    2 wall + C + X ≥ T + S + w.

To see this, let O be actual overlap. During j there is at least
w − O idle time, disjoint from the idle time S. Add O ≤ C + X.
Even if another cost lands on an isolated job this reasoning
still holds. Do not also add X to T when it is already included.

In microseconds the cancellation step has the following interface.

~~~lean
theorem window_cut (wall T S w O C X : Nat)
    (idle : T + S + w ≤ 2 * wall + O)
    (capacity : O ≤ C + X)
    (deadline : wall ≤ 36000000000) :
    T + S + w ≤ 72000000000 + C + X
~~~

Apply monotonicity to both summands on the right of idle and
reassociate. The chain calculation below uses exact rational
prices before conversion to integer microseconds.

## Two certificates

Use the peak sums, dependencies and member lists of WholePrune2752
at b3fa1a481. Allow each process the full common relief even for
the three unaffected jobs. A pair is retained when its old sum
is at most 20 GiB plus twice the relief. This relaxes the screen.
Test the byte immediately below each claimed threshold. A smaller
allowance can only delete partners. All displayed numbers here
are job indices without the B prefix. Each group in braces is
a chain, listed with the longest base job first.

| Time credit per affected job | Relief tested B | j | Always solo at this relief | Partner chains |
|---|---:|---:|---|---|
| 0 | 829374463 | 198 | 176, 228, 230, 231 | {206,192,186}, {202} |
| 0.53 | 753221631 | 63 | 176, 198, 228, 230, 231 | {157,129,96,186,67,74,106,147,82}, {153,93,123,70} |

The verifier checks the full union and a forbidden intermediate
for each pair within a chain. Only the second row uses time credit.

| Credit | T | S + w | C | Necessary X in seconds |
|---|---:|---:|---:|---:|
| 0 | 66938.995204 | 5380.49 | 128.21 + 76.43 | 114.845204 |
| 0.53 | 66585.485204 | 5517.85 | 65.42 + 36.71 | 1.205204 |

X is a lower bound on additional work assigned to these particular
partner sets out of the 24211.115204 unplaced seconds. The second
cut is sensitive to just over one second. No such localization
hypothesis is needed for the weaker WholeExternal thresholds.
Repacking or changing the dependency graph requires a new check.

## Replay

Run `python3 -I -B docs/reduction/scripts/OverlapWindow2752.py Trim.670.tsv TABLE ProductTimes.tsv needed2`.
Use TABLE from [Untimed2752](Untimed2752.md), ProductTimes.tsv from
NonceTimeRank2752 and needed2 from NonceTimeExternal2752. The
script pins all four digests. It applies the PC group prices
and observed clipped costs, 0.58 s per untimed residual and
9.40 s per launch. The I3 sensitivity subtracts 0.53 s on 667
affected jobs. No other changes in time or inventory are assumed.
