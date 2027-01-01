# Complete pieces of sizes three to six at 2752

## Which cells

In [deep_of_accounts](../../src/Uniform2754OrderedDeepAccounts.lean)
take the 32 pairs (k,n) with AtEndpoint k (n−1), dates j = 36,…,43
and labels m = 0,…,3. The size is d = m+3 by
[counted](../../src/Uniform2754HighSourceOrbitClasses.lean). Write
w = weightBy HighSource.dest k (n−1), L = Load.unitCap k and
W = 2^20 w L. A price in ticks bounds 2^20 w · piece, so divide
it by 2^20 w for the late field. Each group has w positive by
its active witness. The L in occurrenceCost is included once.
On these dates [coarseBase](../../src/Uniform2754OrderedPool.lean)
uses late directly and partBill has no gap term.

## Keeping the physical size

At cut 40 use the size-specific comparison of
[Guard §1](Uniform2754WorkerThreeGuard.md) for dates 36…39.
At cut 44 the published sum inequality alone does not price any
individual size. Here is the restriction needed at dates 40…43.

In [Last four](../../src/Uniform2754ChainOrderedProofLastFour.lean)
define evidence at d by retaining prior and asking for a realization
of length **equal to d**. Use the same witness in oldEvidence,
since pastFrame changes no list. At an actual completeClass on the
refreshed column use [selected](../../src/Uniform2754HighSourceMenu.lean)
itself. Under whole, unfolding the conditional gives the realization
from physicalShapes and counted gives the required length. This
supplies closeExtract at d, with the same terminal guard from deepAt.
Do not choose an arbitrary witness of chooseWhole at this step.

Choose one witness of that new evidence when it holds. Define the
batches as in Last four with this choice. For closeOuter average
the class indicator over finishColumn. Without evidence every
summand vanishes. With evidence each summand is bounded by the
terminal guard indicator. Use shortMean and refreshEnd as before.
In closeRegions take the region containing the bucket by prior and
the list chosen at d. The product membership proof uses just
realization and history, so the same two nonnegative sum inclusions
apply. The witness has length d ≥ 3 and is nonempty for reduced.
Thus guardAt bounds the class by the average of the resulting
region charges.

Every new batch member comes from a bucket in the region with a
realization of the listed marks and length d. These are the data
used by [Cohort44](../../src/Uniform2754ChainOrderedProofCohort44.lean)
in batchInner and reindex. Use menuCode and eligible44 on that
realization, then uniqueMarks on the code comprising the template,
owner set and permutation. Distinct lists cannot share a code.
Hence the single size-d shapes sum dominates, and folded gives
the size-d basket. This repeats the argument with restricted
batches. The new choice need not belong to the old choice image.

## Four short template counts

Use h = 45−j. In [routes](../../src/Alias29CoverSteps.lean)
the generation cap for d is min(h,d−1). If h ≥ d−1, divide the
nonnegative endpoints by 2^(h−d+1). The tile choice, strict and
weak order tests and terminal equality are preserved. The initial
previous endpoint −1 just tests that the first left edge is
nonnegative. It can remain −1. Thus one row per d suffices above
the threshold. Counting by the final generation starting at zero
gives the following vectors. Omitted entries are zero.

| d | h ≥ d−1 | Smaller nonzero cases |
|---|---|---|
| 3 | 1,2 | |
| 4 | 3,2,3 | |
| 5 | 8,8,6,5 | h = 3 gives 0,2,3 |
| 6 | 27,20,17,12,8 | h = 4 gives 5,4,8,7 |

At h = 2 only size 3 remains. At h = 3 size 6 is absent.
Equivalently use [countLimit](../../src/Uniform2754ChainOrderedProofNativeTrim.lean)
with d ≤ 1+2^(h−1). This removes 32·(3+1) = 128 cells.

## A two-band price per size

For the tighter route, retain the **ordered prefix** up to the
boundary s = 40 or 44 of the word containing the miss at t = j+1.
This is a different prefix requirement from the size-restricted
Guard basket above. In particular we cannot infer the following
coefficients from the total basket inequality. The ordinary Guard
replay for these four sizes alone costs 117,444,268 ticks.

Use the model normalization of `CUT_TABLES_SPEC.md` and
`Uniform2754ChainRepairPhysicalEndGuardBill.py` (private handoff
`bramcohen/lead-handoff`, regeneration driver `run_all.sh`).
Let A(k,f) be the nonnegative prefix coefficient for this cell with
d owners already placed, k surviving centres and f further ordered
labels, including point costs. Write S for the dot product of the
template row above with (1,2,4,…). The full values are 5,19,88,359
and the two shortened rows give 16 and 101. Require the prefix
supplier to justify, in ticks, the cell inequality

    2^20 w · piece ≤ W S Σ_{k+f≤n+1−d} A(k,f) Rₛ(k,f).

Here k is a centre count, independent of the width index. The
following formulas eliminate both floating cut tables. Use P and
D of [Guard §4](Uniform2754WorkerThreeGuard.md), with P in actual
units including the divisor 1020^5. Put

    R₄₄(k,f) = P(0,k,f) / f!
              = Σ_{a≤4−f} binom(k,a) merged(a,f) / f!
    R₄₀(k,f) = Σ_{r=0}^f binom(f,r) H(k,r,f−r) / f!
    H(k,r,b) = Σ_{i,l} Dₖᵣ(i,l) P(l,i,b)                 if k+r ≤ 8
             = 6^r max_{l=0,…,4} P(l,k+r,b)              otherwise.

Indeed P(l,i,b)/b! convolves the cut-44 row at i with l copies
of the cover sequence ρ, by cancelling binom(b,v)(b−v)!/b! = 1/v!.
For r assignments in the new word the unordered normalization
is 1/r!, giving the factor binom(f,r)/f!. The second branch bounds
the word by its total mass since i ≤ k+r and P is increasing in i.
At cut 44 this uses all subsets of the k centres. The single
`due44` entry for exactly k centres would be insufficient.

Multiply the resulting right side by 1025/1024 as in the archived
debit. Sum over groups and dates in each band, then take one
ceiling. With the archived decimal A entries taken literally, the
bounds and the original sum of 1+ceil per cell are as follows.

| d | 36…39 | 40…43 | Combined | Original | Margin |
|---:|---:|---:|---:|---:|---:|
| 3 | 2,126,149 | 1,228,641 | 3,354,790 | 3,355,173 | 383 |
| 4 | 123,446 | 70,631 | 194,077 | 194,462 | 385 |
| 5 | 8,935 | 4,560 | 13,495 | 13,895 | 400 |
| 6 | 645 | 296 | 941 | 1,341 | 400 |

This uses 3,563,303 of 3,564,871 ticks. One can instead round each
new cell up individually and omit the extra unit. This gives
3,354,931, 194,207, 13,639 and 1,085 ticks, still saving 1,009.
The savings concern totals by size. Cellwise domination by the
old rounded numbers is unnecessary if the late field is refilled.

## Outstanding proof and checks

The table is an estimate on the model. To use it on physical
events, expose the history and the chosen size-d roles, omit the
intervening tests, then condition separately on each label's site
at s before reading the next rank word or guard. The prefix proof
must keep the centre count and the ordering of further labels.
For a site last exposed at e, injectivity of the next min(11,s−e)
fair bits gives a point bound 2^−min(11,s−e). Improving that to
16/2048 for a recent noncentral role requires excluding arrival
in fewer than seven steps. The owner simplification requires
excluding a return to the target cone except at the shared child.
Both exclusions need proofs for the actual events. Also needed
are the endpoint history partition, domination by outward-rounded
prefix moments with a certified error budget and the identification
of the physical word with D. The decimal inputs certify none of
these. With unchanged normalization one sufficient numerical test
is to rerun the two band sums on proved majorants, charging any
remaining additive errors to the four margins separately.

Run `python3 -I -B docs/reduction/scripts/deep_other_2752.py`
for the public template check. One argument, the Guard `--detail`
rows from [Guard §6](Uniform2754WorkerThreeGuard.md), checks
the looser comparison. Three arguments in order, `guardrows`,
`alias29_high_totals.csv`, `Uniform2754ChainRepairPhysicalEndGuardBill.csv`
from the private regeneration, check input hashes, exact agreement
of all 32 group weights with the public formula, row coverage, the
two rational bands and both rounding conventions.

The [replay manifest](replay.toml) uses the public template check
for 32 pairs and 128 zero cells. It requires no private inputs.

    python3 -I -B tools/replay_notes.py deep_other_2752
