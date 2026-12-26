# The ordinary law for one Product row

**Paper proof, unrefereed.** This addresses item 11 of
[the ordinary map](CandidateOrdinaryMap.md). It identifies the
physical exponent on each labelled tuple of runs, before summing
over any of their prices. The paper statement called
`FourStep.portion_full` is derived here using public definitions.
The resulting row acts directly on the Product continuation.
There is no comparison hypothesis with a previously priced row.

## 1. Three counts in a block

Fix q>0 labelled helper paths and a target path on the 2,049 sites.
Use initial width u∈{16,32,64}. The Product cells use 16 or 32.
A step from y with bit c goes to 2y+c modulo 2049. At a given
date call a helper at the target site a center. With the target
bit fixed, use the [events](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsEvents.lean) below.
The last column counts a helper whose **chosen** child reaches
one of the two target children from a different parent.

| Event | Center before | Center after | Digit test | Activation for pricing | Incoming |
|---|---:|---:|---|---:|---:|
| follow | 1 | 1 | test | 0 | 0 |
| depart | 1 | 0 | automatic | 0 | 0 |
| enter | 0 | 1 | silent | 1 | 1 |
| visit | 0 | 0 | automatic | 1 | 1 |
| send | 0 | 0 | test | 1 | 0 |
| silent | 0 | 0 | silent | 0 | 0 |

For a send it is the unchosen child that equals the target's
unchosen child. The two chosen-child tests in `emit` have already
failed. In particular a send counts for pricing while leaving
the last column zero.

In block j let m be the number of labelled activations, e the
number of labelled sends and A_j the sum of `added` at the four
target parents. By [classify](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean)
the valid run is dark, an initial streak, a join followed by a
streak, a visit or a send. Its four events identify it uniquely.
Each label has at most one activation. In the notation of
[eventUsed and eventExtra](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean)
the number of labels satisfying `Used` is m, and the number
satisfying `Extra` is e. In [blockLabels](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Contacts.lean)
this gives the exact equality m=A_j+e. Equivalently, sum the
last column using [Tapes.increments](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Population.lean).

| Quantity | Value |
|---|---:|
| [ChainBins.arrivals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainBins.lean) | m |
| [Contacts.charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Contacts.lean) | m−min(1,e) |
| Actual block contribution to `activations` | m−e |

For example, take a target at zero following four zero bits.
A center can follow throughout, and two labels at site 1025
with bits 1000 both send on the first slot and then stay silent.
The block is fully occupied. The three counts are 2,1,0 in
the order displayed. To realize this on full routes, take the
block starting at time 12, keep one label on the target
through time 44, and start each sending label at 1 with the first
12 bits encoding 1027. Indeed (2^12+1027) mod 2049 is 1025.
Repetition of labelled helper paths is allowed.

## 2. Which exponent belongs in the root allowance

Use the [route definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Owners.lean).
Let i be the target count at depth four, τ the number of groups
of size at least two at that depth and K the terminal count.
Up to and including time four the site is the ordinary integer
obtained by appending bits to the start, because 64·2^4<2049.
Thus each such group is exactly one start and four bits.
There are no incoming labels through those first four moves.

Define the portion of a target to be its
[whole-route credit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Tree.lean) times

    σ(i) · 16/(q+30τ),     σ(0)=0, σ(1)=1/16, σ(i)=2/i for i≥2.

A full route has a center at every time including 44. By
[exactCredit and occupied](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Population.lean) its credit
is K divided by two to the number of actual activations, while
a nonfull route has zero credit. Group the 44 terms of
[entrySum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Contacts.lean) by block. The identity
called `portion_full` is therefore

    portion = [full] K 2^(−Σ_j A_j) σ(i) χ(τ) / q,
    χ(τ) = 16q/(q+30τ),       A_j = m_j−e_j.                       (1)

The convention for σ(0) is immaterial on a zero-credit route.
For each four-bit prefix the sum of credits over all remaining
forty-bit strings is at most i by `creditSum`. Multiplying by
the common factor above and adding gives at most one, as each
singleton costs 1 and a group of size i≥2 costs 32≤i+30 in
units of 1/(q+30τ). Summing separately at each start gives the
site share used in [Product root](Uniform2754WorkerThreeProductRoot.md).
In particular no new threshold allowance has been introduced.

## 3. Direction counts and first entries

Hold the target fixed. A helper streak follows on the interval
[l,r) and departs at slot r<4 or ends centered at r=4.
An initial streak starts at l=0. A join at slot t starts its
streak at l=t+1. The theorem
[prescribed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsSegment.lean) fixes the helper bit
at every nonsilent slot. Thus among 16 direction words the streak
condition alone contributes

    D(l,r) = 2^(3+l−r)   if r<4,     D(l,4)=2^l.

There are r−l follows and one opposite bit when r<4. When
r=l<4 even the zero-length streak has its departure bit fixed.
For l=4 the factor is 16. These are precisely the copy counts
of [Run.atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean) with boost one.

For an outside activation the bit **at** t and the parent site
there are both forced by [requirement and forced](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsEvents.lean).
The first-entry rate pays for this bit as well as that site.
It remains to pay for D(t+1,r)/16 on a join and one on a visit
or send. In particular there is no further factor two on a
send. The boost parameter in `Run.atom` affects only copies.
The digit offers in `frameValue` agree for either boost.

To see the split in integer units, give an activated label the
reference rate 1/4096. Its denominator including its rank word
is 32768N since all the activation copy counts are even. Before
restricting the word, the numerators per word are D(t+1,r)/2 on
a join and 8 each on a visit and send. A center uses D(0,r) over
16N. For a separate combinatorial check, range over **all**
helper starts relative to a fixed target
start. Each of the 2^t bit prefixes reaches the required parent
from exactly one start since 2^t is invertible modulo 2049.
The activation bit is fixed, the remaining follows and departure
are prescribed, and the unused bits are free. The run
classification ensures no other contact is possible outside
this run. The resulting counts are D(t+1,r)/2, 8 and 8.
This check over all sites does not give the activation probability
on the restricted physical history.

For that probability, let u be the initial width and a=4j+t
the date of a first activation off the target root. From
[reachable and priceOrigin](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsInitial.lean)
we need u·2^a>1024. The first possible slots in block 1 are 3,
2 and 1 for widths 16, 32 and 64 respectively. None is possible
in block 0. For a required parent z, omit the root site from
the u possible starts. The number of prefixes reaching z is at
most

    ⌈u·2^a/2049⌉ − ⌊2^a/2049⌋

by [firstCap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsBits.lean). The initial interval
has length u·2^a and the removed interval has length 2^a.
The specified bit divides this bound by a further two in
probability. Dividing by 2(u−1)2^a gives at most `startRate u j`.
Previous silence conditions can only remove prefixes in this
count. The denominator remains the initial mass.

More generally, on any ordinary
[history](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairStatus.lean) of mass M,
restrict the helper set to the specified run. For each nonempty
piece [update](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryTransfer.lean) gives
a new ordinary history with mass M times the
[price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryProfile.lean) of the run.
For a release, this uses its release date, slot and radius
rather than the initial-site interval. For every run, dividing
by the new mass and multiplying by its price recovers the
old normalization on that piece. The mass is positive by
[totalHistory](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairTail.lean). All the
rate bounds are therefore applied to unrenormalized counts.
No estimate on the probability conditional on passing earlier
silence tests is required.

At the start of a block write (k,x,y,h,w) for the counts in
[Product steps §2](Uniform2754WorkerThreeProductSteps.md#2-partition-before-taking-any-maxima)
and n=q−k−x−y−h. A first activation comes from the n−w free
labels. This class may also include previously released labels,
by [kind](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryFlow.lean). For the choice
of one activation among the n, with none of the h fresh ones,
write R=4096·`startRate u j`. There are exactly n−w choices
charged at most R and w older choices charged at most the
slot profile (2,1,1,1) by
[envelopeBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryEnvelope.lean).
Older labels first occur at block 3 or later, where R≥1.
The factors (n−w)Rρ for an ordinary row and wRρ for a marked
older row therefore suffice, with ρ=40/39. This also explains
why the second factor can use R. Each retained activation,
including a repeat or a send, gets one ρ. This is separate
from the actual exponent in (1). For several activations the
selection expansion is in
[Product steps §4](Uniform2754WorkerThreeProductSteps.md#4-selection-weights).

## 4. One physical row

Fix one labelled tuple of valid runs, a target and all preceding
history data. Write N for the radix and z for one rank word per
helper. Under [drawAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsDrawAll.lean) these
words have the uniform product law independently of the cores.
The four digits of each word are still joint. Let F(z) count
the target words passing all four tests of §1. This is
[Frame.outcome](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean) since
`frameValue` identifies it with the numerator of the physical
frame. The helper digit has to be at least the target digit
at a test. It is the coordinate maximum over the helpers that
matters, and a slot with no signal passes no target.

Call the tuple occupied if a center exists at each of its five
times. For input lane r and any successor vector V let δ include
the shifts of the two depth-four factors for this step, zero if
neither applies. Put H_b(z)=`bin N (F z) b` from
[BinMass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29BinMass.lean). The unrounded rank law for
the continuation bound is the average over z of

    F(z) V(0)/N                         if r=0 or not occupied,
    Σ_(b=0..11) H_b(z) V(cl(r,b+δ−(m−e))) / (2048 N)   otherwise.   (2)

To use (2), take V nonnegative and decreasing. To bound
a physical fee, take V to bound the residual tests at its lanes
after the quota and terminal-witness comparison, as in
[Product steps §3](Uniform2754WorkerThreeProductSteps.md#3-splitting-a-fee-into-lane-reads).
The tuple's price is separate from (2). For each fixed subset
of selected labels, sum the average of (2) times the product
of their run prices and center prices over the run tuples.
All terms are nonnegative. By the restriction and mass
calculation of §3 this bounds the integral on the corresponding
physical pieces. The discount, refunds and quota probabilities
are applied as in Product steps. In particular (2) is not a
claim that individual directions are resampled after a run
has been seen.

To prove (2), on an occupied block use the two adjacent dyadic
amounts for F/N. At each b the scaled mass 2048N times the
mixture probability times 2^(−b) is H_b. Indeed at b=0 this
is max(0,4096F−2048N). For b>0 it is the positive part of

    min(4096F−2048N/2^b, 4096N/2^b−2048F).

These are precisely the two nonzero candidates in Product
steps (4), including the dyadic endpoint case. Their scaled
sum is 2048F. The threshold is shifted by b after factoring
out 2^(−b) by homogeneity. Apply (1) to obtain the shift
b+δ−m+e, with clipping as in Product steps. Thus a send raises
the rank bin by one and the row subtracts m. Both operations
are needed. Take the average over z.

For occupancy at slot d=0,…,3 use the central column of the
events. At the final time use the live column at slot three.
This is exactly the criterion
[keepIff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainBins.lean).
If the endpoints are occupied and L is the set of missing
interior times, the signed sum over M⊆L of (−1)^|M| is the
indicator L=∅. These M have integer masks 0,2,…,14.
Forbidding a center at M excludes a streak when M meets
[l,r], including a departure at r, since the helper remains
a center until that move. This proves the mask calculation
after multiplying the per-label factors. A missing center
kills the **allowance** for the entire route by (1). Its
word fraction can still be positive. Taking the full weight
minus the occupied weight gives the flat branch of (2).

At lane zero the fee and the positive part are linear in the
remaining amount. All dyadic bins have the same continuation
and their sum gives exactly the first line of (2). The σ
and χ probabilities both sum to one. Hence lane zero propagates
the ordinary mean through the unrounded rank step, even on a
disconnected route. Replacing selection factors, guard values
and cumulative rank weights by their upper roundings still
gives an upper bound there. The first-failure branch also uses
the linear amount by [Product scalar §4](Uniform2754WorkerThreeProductScalar.md#4-first-discard).
This identifies the lane-zero read in the two grids.

The old [ChainBins.row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainBins.lean)
uses m alone in the shift and
[Lanes.nextLane](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Lanes.lean) has an upper limit of
65. Equation (2) uses the actual m−e and the Product limit 48.
It follows directly from (1), the word law and the fee split.
Neither an equality of the old rows nor a bound by their
aggregate price is used.

## 5. Checks

Run [ProductEvents](scripts/Uniform2754WorkerThreeProductEvents.py)
from this directory.

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductEvents.py
```

For any given target direction word, the tests in each slot
depend on the helper's displacement from the target. That
displacement updates by doubling and adding the difference
of their bits, modulo 2049. Setting the target start to zero
therefore covers all start pairs. The check compares the
event sequence, the five occupancy bits and the direct incoming
count with the count formula for all 2049·16²=524,544 blocks.
It finds 24 run types, including dark. It also checks the
interior signs for every five-bit occupancy pattern, the 114
eligible first dates over the three widths and the bin identities
for all 3,728 choices 0≤F≤N at the three distinct radices.

The remaining sum over rank words is checked in
[Product steps §9](Uniform2754WorkerThreeProductSteps.md#9-reproducing-the-integer-rows).
In particular its unrounded ordinary exits reproduce the
independent linear count before the 60-bit rounding.
