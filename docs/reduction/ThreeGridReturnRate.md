# Return rates at the three-grid cut

**Two units per specified alias suffice after summing the singleton
choices in the row 10 pilot.** One unit is 1/2048, before the half
for a specified helper turn. For a fixed released prefix the sharp
uniform maximum is four units. Only a singleton send returning
exactly nine turns after release needs four. The distinction matters
when multiplying the rates for several helpers.

Use j = 27, width 16, 14 original labels, the
[seven changes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridChanges.md) and the
[reserved calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridReserved.md#L1-L41). Sections 1–2 count
a single relative path. Sections 3–4 give a comparison of positive
sums for this pilot. They assume the coverage, insertion and terminal
bounds used there. This is a paper argument. The
[common-multiplier test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridReturn.md#L39-L52) alone does not
certify the booking.

## 1. Count at a specified site

Fix the target and a helper prefix through site r. Write Δ for
helper site minus target site at r, modulo m = 2049. For v = r+h put
L = 2^h and read the h target bits starting at r as an integer t,
earliest bit most significant. By
[step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/src/Alias29Population.lean#L8-L11) and
[motion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/src/Uniform2754ChainRepairRewind.lean#L15-L21), a helper suffix of value
w lands at difference LΔ+w−t. For twice that difference to be
σ ∈ {−1,1}, the exact number of suffixes is

    c = (t + (m+σ)/2 − LΔ) mod m,       0 ≤ c < m,
    N = floor((L + m − 1 − c) / m).

Indeed the allowed w in [0,L) are c, c+m, … below L. The rate is
N/L. Take half for either prescribed turn at v. There is no factor
two for the two signs when the kind of entry already specifies one.
The relative motion also applies to an offset origin by
[look](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/src/Uniform2754ChainThreeTrace.lean#L44-L60).

This counts **unrestricted continuations of a prefix**. A condition
on the suffix, such as a prohibition of earlier contacts, can only
remove words from this count. Keep the denominator L when taking
that upper bound. Do not divide by the number surviving a future
test. For several labels fix the target first, use a separate suffix
on each label, and sum over the allowed prefixes. One may discard
cross-label restrictions before multiplying upper bounds on these
counts. A prescribed later rank test can still be imposed on the
joint word.

## 2. Releases and the exception

Let ε be one minus twice the current target bit. A visit gives
difference ε at the next site. On a send the alternate child is
the sibling, so a departure gives 2ε. The other possibility is
zero and continues a centered stretch. A selected silent departure
gives a unit difference by
[change seven](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridChanges.md#L190-L216). These facts also follow
from the [sibling and direct tests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/src/Alias29ContactsRepair.lean#L48-L52).
In particular a centered helper's departing turn is a visit.
Only the send alternative of a singleton at an alias can make a
double-unit release.

For each fixed target and each specified sign the following entries
bound 2048 N/L.

| Absolute release difference | h ≤ 8 | h = 9 | h = 10 | h ≥ 11 |
|---|---:|---:|---:|---:|
| 1 | 0 | 0 | 2 | 1 |
| 2 | 0 | 4 | 2 | 1 |

The absolute unrolled difference lies between 1 and
(|Δ|+1)L−1. An alias needs at least 1024. Through h = 10 each
residue occurs at most once. At h = 10 with Δ = 2 the only
possibility is t = 1023, σ = 1. For Δ = −2 it is t = 0, σ = −1.
From h = 11 on, ceil(L/2049) ≤ L/2048 since the right side is
integral.

For sharpness take target owner zero and all target turns zero.
Start the helper at owner eight with the first seven turns
0000001. At site 7 the helper is at 1025. Turn one sends and
releases at difference 2 at site 8. At 17 the length-nine suffixes
of values 0 and 1 land at 1024 and 1025 respectively. Each site
therefore costs 1/512. This refutes a pointwise two-unit rule even
with the target fixed. It is an example of a local path, with no
assertion about the other labels.

## 3. Sum the alternatives at the departure

Work with labelled terms before counting subsets of interchangeable
labels. Use the [retained events](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridPairs.md#L7-L17) and the
[single selected inner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridChanges.md#L123-L157). Charge chosen outers
at fixed identities by the [insertion bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridPairs.md#L19-L26).
Each costs at most 1/128 including any increase at the following
appointment. The [refined charges](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridReserved.md#L5-L15) also satisfy
this ceiling per identity. In the nine-turn case there is no space
for an intervening selected outer. More generally the short windows
below span at most fourteen turns from release to alias. A release to
an outer and then another alias would need at least nine turns on
each leg. The zero entries survive these insertions.

At this stage one can drop sign compatibility as in Pairs. To use
the sharper target average in Reserved, first impose that one inner
at a selected date has the required sign. Bound all site counts by
the target-independent table in §2. For each selected date i the
types constrain the product of adjacent target signs at i and i+1.
These are distinct edges of a path. Thus each costs a half in the
head average. A singleton visit and a singleton send at the same
source prescribe the same sign relation to the preceding turn.
Finish this averaging before the following comparison. The proof
also works with the coarser charge that omits the half.

### 3.1 Group by the next alias

Process source turns s from 7 to 17 in increasing order. These
are all possible sources of the exception since v = s+10 ≤ 27.
At the current source, let K be the set of original singleton
visits or sends at s whose next retained alias is at s+10.
Keep its size k and all its identities. The group is empty of
exceptions when k = 0. For k ≥ 1 we have the following facts.

* The k labels must all send for a positive term at rate four.
  A unit departure at s+1 cannot reach s+10. At the source alias
  a visit and a send each prescribe one helper turn, hence have
  equal local weight.
* Each label returns. At its departure it takes neither an active
  ending nor a named marker. The pilot has an ordinary pass at s
  and no restart there. Keep all helper and target rank words fixed.
  Replacing any one of these sends by a visit forces direct success
  at s. It does not change any other rank test. Preserve the alias
  at s+10 and its subsequent path as a counting term, even for the
  visit alternative.
* Compare to all 2^k choices at **two units each**, including the
  formal visit returns just introduced. Those visits need not be
  physically realizable. All k source aliases and all later specified
  turns still pay their original factors. Only the k return site
  factors are being replaced.

If direct succeeds with all sends, all 2^k choices succeed directly.
Their total factor is 2^k · 2^k = 4^k. This proves the direct-only
case, since a required pass failing with all sends has no term there.

### 3.2 When the pass needs a pair

Now suppose direct fails with all sends. The plan selects one inner
and there must be an outer. Remove this selection at s for the
comparison. There are 2^k−1 choices containing a visit that now pass
directly. They supply a fraction 1−2^(−k) ≥ 1/2 of 4^k.

Fix all the other retained paths, momentarily erasing a silent inner
at s+1 if one was selected there. Let b be the number of nonsilent
retained aliases at s+1. For an inner on one of those aliases there
are at most

    b (14 − k − b) ≤ 42

ordered choices of the two witnesses. In fact the outer at s+1 has
doubled difference 3ε by the
[two-child predicate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/src/Alias29ContactsGuard.lean#L6-L7) and absence of a
visit. The b aliases have doubled difference ±1. The k sends have
doubled difference 4ε. These three sets are disjoint. The total
nonsilent weight relative to the erased term is at most 42/128.

For a **silent inner** remove its alias at s+1 and unit release at
s+2 as well. This label supplied no direct test there. The inner
served only the removed selection. All restrictions requiring it
to be the first witness have already been relaxed. For each erased
record the possible label and outer identity have at most 14²
choices. Restoring the specified alias and turn costs at most
(4/2048)/2 = 1/1024. Restoring its effect on the next payment
costs at most a factor four, as follows.

1. With another alias later, the old label after erasure is
   untouched or has a gap of at least nineteen from the preceding
   release. The gap into the erased alias was at least nine, with a further
   turn for its release and at least ten to the next alias. The older base
   in [prim](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/scripts/three_grid_pairs.py#L63-L68) is at least 1/2048 at the next
   alias, versus at most 4/2048 with the insertion. Keep the same
   next kind and turn. If that alias starts an alignment, assign
   it to its original word.
2. With a subsequent named marker and no further activation, the
   erased label is eligible in the older pool. Restoring a unit
   release no later than 19 costs at most the factor two in the
   [marker table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridPairs.md#L52-L61). Work with fixed names before
   dividing by the common subset count.
3. Idle costs one on both sides. For a final ordinary active option
   the [cold table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridReserved.md#L28-L41) costs at most four times
   the older price in each lane. The latest erased release is at
   19, so the late A exclusion is unchanged. The coarser Pairs
   settlement has the same comparison.

Thus the total ratio for a failed all-send test is at most

    42/128 + 14² · (1/128) · (1/1024) · 4 = 2737/8192 < 1/2.

This fits the choices containing a visit. Those choices were unused
in this case. Whether the all-send rank test succeeds is determined
by the remaining record and the fixed ranks. A deleted silent event
at s+1 does not change that test.

### 3.3 Multiple exceptional dates

More formally, expand with the exact single-inner requirement and
with outer identities summed only over the possible labels at
each date. One may relax other compatibility tests between dates.
At unprocessed sources keep the exclusion of simultaneous aliases
and the k departures from the outer choices. At a processed source
use the uniform outer count (thirteen in Reserved, fourteen in
Pairs), with the original direct test. Sum the alternatives in
§3.2 by their erased record. Specifying the erased inner and
outer identities and whether the inner was silent recovers every
lift needed in that sum. The nonsilent alternatives keep their
alias. Only the silent alternative deletes an event.

An erasure at s+1 can remove the return of an earlier exceptional
source. That source has already been processed, so its earlier
payment no longer requires a gap-nine return. Its release can
wait in the ordinary pool. The erased event was silent, hence
cannot itself be a later singleton source. All later exceptional
sources and their witness exclusions remain in place. This gives
the induction over s. Keep the new rate on **both** alternatives
of an exceptional singleton at each step. After the induction one
may enlarge the one choice of inner to nonempty subsets and use
the [signed rank transform](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridPairs.md#L36-L46). The comparison
is on nonnegative terms before inclusion and exclusion.

## 4. Word multipliers

For a release at b+i+1 with i = 0,1,2,3 in a word starting at b,
assign the next alias to its singleton or silent turn's word, or to
the word in which alignment begins. As in Pairs include alignment
at site 28 in the last word. For a future word d the alias slots
are v = d−1,…,d+3. Use h = v−b−i−1 in §2. On the two singleton
alternatives together take 2 at h = 9 by §3. Centered departures
and selected silent releases keep zero there.

Taking maxima over i gives the following factors in slot order.
They multiply 1/2048. One can use the same factors on prim(v)
since all positive return entries occur at v ≥ 7.

| Release group at d | d−1 | d | d+1 | d+2 | d+3 |
|---|---:|---:|---:|---:|---:|
| X, sites d−11 through d−8 | 2 | 2 | 2 | 2 | 1 |
| Y, sites d−7 through d−4 | 0 | 0 | 0 | 2 | 2 |
| Most recent four | 0 | 0 | 0 | 0 | 0 |

For a smaller state, take maxima over v instead, retaining i at
release. This gives coefficients for the
[scheduled calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/ThreeGridReserved.md#L17-L26).

| Source | d = b+8 by i | d = b+12 by i |
|---|---|---|
| Centered departure or selected silent exit | 2,0,0,0 | 2,2,2,2 |
| Singleton visit and send after summation | 2,2,0,0 | 2,2,2,2 |
| Unit before summation | 2,0,0,0 | 2,2,2,2 |
| Double before summation | 4,4,0,0 | 2,4,4,4 |

For the first two rows, multiply the unassigned release term by
1 + αY + βX where α,β are the two entries for its slot. A Y or X
degree forces one arrival in that word. It cannot be chosen again
from the available pool. A label left unassigned becomes available
at b+16. Keep immediate active and named alternatives separate.
At b=16 only the Y reservation is needed, and from b=20 neither is
needed. The marker coefficients for an ending at b=16 stay those
of the actual unpaired kind. In particular a blanket replacement
of four by two in the [exit routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/scripts/three_grid_pairs.py#L90-L118) misses
the singleton **visit** reservation at i=1. The extra reservation
is unnecessary on a live center that visits in that slot.

The common rate 2/2048 divided by the smallest
[first(v)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/scripts/three_grid_pilot.py#L23-L35) is 15/7, below the crossing
3.200265 in the lower test. This compares only the reactivation
allowance after summing the specified branches. Keep the different
first-arrival rates, witness charges and terminal options used by
the upper. No comparison of whole prices follows from the crossing.

## 5. Checks

Run the [checker](scripts/three_grid_return_rate.py) with assertions
enabled.

    python3 -I -B docs/reduction/scripts/three_grid_return_rate.py

It extends both children for each gap from zero through 27 and
compares 295,032 residue counts with §1, including both signs.
It also checks the endpoint example, the constants for every k
and b in §3, the first-rate minimum and both word tables. The
argument that the grouping preserves the other payments is on paper.

For the numerical comparison run the same command with `--pilot`
on the [Reserved source](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/scripts/three_grid_reserved.py)
and its dependencies. Use the Pairs C++ and GMP setup. The checker
changes the two reservation coefficients in memory and leaves
the marker and closing rules unchanged. The source checkout must
contain the pilot scripts. The reading of the gap limits uses Git.

Use the corrected grade-zero tariff of 1/512 before the
long discount for both final outer flags and generation-zero far.
The [closing routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af34d5513b9da36621cbb59f866a853c7b658d0e/docs/reduction/scripts/three_grid_reserved.py#L18-L70)
includes the residual and the lane-specific last-outer allowances.
It uses the original named charges at generation one and the
original encoded near charge.

With pairing, the pilot gives **27,751,559,695 ticks**
(6.461414 μG rounded up). The same schedule before pairing gives
27,793,996,037 ticks. Pairing saves 42,436,342 ticks.
The result still exceeds the 9,245,999,665
ticks booked. The [age-dependent comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8ec8537c1ab3f2f602e1fbba923ec547794e32f6/docs/reduction/ThreeGridAging.md#L4-L11)
also explains why the earlier crossing alone is inconclusive.
It adds opening terms and tests uniform multipliers. The scheduled
upper here keeps the zero slots and unequal source coefficients.
