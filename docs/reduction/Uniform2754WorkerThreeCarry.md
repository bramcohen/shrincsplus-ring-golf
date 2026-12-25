# Counting one more center for a final pair

**Paper result, unrefereed.** A pair of alternate sites at
the exit of a free block can cost one additional center in
the continuation. The comparison below pays for that center
even when the last day was already covered. It uses the two
additional centers on the warm terms of the abstract charge.

## 1. Statement

Use the hypotheses and notation of [Two days §1](Uniform2754WorkerThreeTwoDays.md)
or [Free block §1](Uniform2754WorkerThreeFreeBlock.md).
In particular all q≤29 helpers are free with independent
whole histories, and the block has L fully active days.
Take fixed ranks for two or three days, and fresh middle
words with the target word fixed for four days. Use any
subset J of required days, with one qualification. For two
days and q=2 or 3, exclude J consisting of the last day
alone.

At the exit date consider both off-center parents of
the two children of the last sibling, one at distance
1023 from the continuing center and the other at distance
1024. Call them C and H. Write A for the indicator that
both are occupied. Use their actual occupancy, without
testing ranks or looking at a further turn. With N the
physical number on center, N+A≤q since C and H are distinct
and off center.

Let M be the abstract number on center at exit. Set
a=1/1024, c=q(q−1)a²/4, w=c/4 and Z_i=1 on an abstract
hit on day i, c otherwise. Then for v nonnegative and
nondecreasing,

    E[1{Direct or Immediate on every day in J} v(N+A)]
      ≤ E[(∏_{i in J} Z_i) v(M)
           + w Σ_{d in J} (∏_{i in J except d} Z_i) v(M+2)].

Clipping and a common shift of the count are allowed.
The second term uses the same M and the same hits as the
first. We need no independence between the terms.

## 2. Which rows change?

All the upper rows in the two free comparisons retain
the C and H bits. Increasing the set of grants can only
increase the new left payment. In particular granting a
direct hit keeps the additional center when both sites
are occupied. Each owner supplying either final bit exits
off center, and no owner supplies both final bits.

Share the initially centered paths up to departure.
For two days also share the first entry that stays
on the second day in profile A. For three or four days
share the first-day entry in the first profile and its
centered path up to departure. None of these can supply
a final bit. After departure the absolute displacement
starts at one and at most doubles plus one per turn.
In this block it stays below 1023. Thus removing the
shared paths preserves A. Delete the days they cover
from J, shift v by their common exit contribution, and
discard the warm terms for the deleted days on the right.

Let n be the number of remaining owners. Lower the fees
to those for n owners with one exception. In the two-day
calculation with only the last day still required and
n=2 or 3 use the fees for n+1 owners. Indeed either the
original q was at least four, or the original requirement
included both days and the first was deleted. In either
case n+1≤q. This is the reason for the qualification
in §1. It is also sufficient to start with any J and
fees at a load at least four and at least q.

It remains to check the reduced independent rows. The
two-day verifier retains every grant mask and exit count.
For each mask accepted on the left it adds the extra one
exactly when both last bits are set. It may cap the warm
shift at n for this test since the reduced left count is
at most n.

## 3. Checking three and four days

Use the products of avoidance polynomials from
[Free block §5](Uniform2754WorkerThreeFreeBlock.md).
The power of X counts owners exiting off center. Apply
the usual required-day operations on the first L−1 days.
Let P be the resulting polynomial after also imposing
the last requirement if present. Form a second polynomial
B on the same preceding days, using at the last day

    unrestricted − avoid(H) − avoid(C) + avoid(H,C).

None of these four conditions tests the last direct hit.
Every outcome in B supplies both alternate bits and
therefore passes the last requirement in the upper row.
Consequently B counts exactly the marked part of P,
also when the last day is absent from J.

Write U and W for the ordinary and warm abstract payment
polynomials separately. In the avoidance expansion on
S⊆J the coefficients before clearing denominators are

    U      (c−1)^|S|
    W      (c−1)^|S| (|J|−|S|) w.

Index by n+2 minus the paid exit count. The right minus
left polynomial is then

    X² (U − P + B) + W − X B.

Use exactly the integer scale and field width in Free
block §5. No mass grows, since P−B and B partition P.
The extra two fields accommodate the shifts. The prefix
sums check the increasing threshold functions, including
the constant one. Thresholds above n hold automatically
on the left. The counts below list thresholds 0 through
n. The C++ check also tests the two higher thresholds.

| Days | Change masks | Histograms per mask | Thresholds per mask |
|---|---:|---:|---:|
| 2 | 2 | 4,960 | 451,360 |
| 3 | 4 | 1,623,160 | 335,762,240 |
| 4 | 8 | 71 · 4,960 | 128,186,240 |

All 2,369,441,600 comparisons pass. Reinsert the shared
paths and undo the profile mixture as in the two original
comparisons.

## 4. The first active block

The same extra center is allowed on the left of
[Onset §2](Uniform2754WorkerThreeOnset.md) with its
three payments unchanged, using the warm shift of two
throughout. Retain the original q in the fees.

On the base branch the active suffix starts with all its
days required. For h=1 or 2 use §1. In the extra terms,
the two owners selected at the first possible pair
cannot supply the final pair. Their children are already
near the target and at most two further turns remain.
Delete them before applying §1. If this leaves only
the last of two days required, the two deleted owners
supply the spare fee load in §2.

For h=3 there is one active day. Condition on the centered
paths as before, deleting the last requirement if they
already supplied it. Count the remaining n off-center
owners. Use the same physical categories as Onset §4,
now keeping the entry bound 1/3840 from one of the
1920 parents and one specified turn. The integer rows are

| Outcome | Physical, in 3840ths | Abstract, in 2048ths |
|---|---:|---:|
| Direct | 2 | 2 |
| C | 2 | 0 |
| H | 2 | 0 |
| Entry | 1 | 1 |
| Silent | 3833 | 2045 |

The physical categories are disjoint by the short
displacement argument. On the right use the fees at n.
The [one-day check](scripts/Uniform2754WorkerThreeCarry.py)
multiplies these rows, retains the union of bits and
the number of entries, and tests both possible last
requirements and all thresholds 0 through n. All 930
inequalities pass for 0≤n≤29. Reinsert the centered
and selected paths as in Onset.

## 5. What can one center represent?

Suppose a specified free owner is at H and its next
turn u is still fair. Couple it to an abstract owner
on center with turn 1−u and the same rank test. Write
b for the last target bit and r for the next one.
With the continuing center at zero the two sites are

| b | C | H |
|---|---:|---:|
| 0 | 1026 | 1025 |
| 1 | 1023 | 1024 |

On a repeat the real owner visits the sibling on
departure of the abstract owner. On an abstract stay
it can resolve only on a passing rank. It cannot enter.
On a change the real owner cannot resolve and enters
exactly on an abstract stay. Thus a real hit implies an
abstract hit, and a real entry implies an abstract stay.
The C owner supplies neither on that step. This argument
uses the actual rank rule for H, before granting any
extra hits. If the owner enters, the centered turns
can be shared until its next departure.

There is also a short bound on the next distant sites.
For a starting offset y, h turns and target word z
written most significant bit first, a final offset f
is possible exactly when

    (z + f − 2^h y) mod 2049 < 2^h.

Test f=1024,1025 and the C offset given by the last bit
of z. These include the alternate parents of both target
children and both alternates for the preceding sibling.
For 1≤h≤9 the H owner never reaches a tested site. The
C owner can do so only at h=9 and only when the first bit
of z repeats b. There are 1,532 possible C returns in
6,132 tests. In particular the extra center accounts for
the immediate one-step opportunity. A later C return
still needs the [disclosed-site rates](Uniform2754WorkerThreeReset.md).

## 6. Reproduction and limits

Use Python 3.11 or later and the C++20 and GMP setup in
Free block §6. Run from `docs/reduction`.

```sh
python3 -IB scripts/Uniform2754WorkerThreeCarry.py
python3 -IB scripts/Uniform2754WorkerThreeTwoDays.py --carry-pair
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --carry-pair --jobs 2
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --carry-pair --jobs 2
```

This proves a local comparison and a one-step coupling.
If several owners are at H, choosing one of them does not
by itself pay for all the others. Conditioning on which
owners supplied a pair can reveal information about the
unselected owners. Applying the comparison again requires
a valid continuation bound on those histories. Pending
tests, pins and the full ledger remain separate.
