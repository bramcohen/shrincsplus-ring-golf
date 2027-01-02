# RS-22 and RP-2. Price for the size plan

**Credit zero bytes to the sieve route.** The pre-regeneration gross
estimate overlaps RS-11 (116bc0ac0) and the exact front consumer. Keep the installed
route. This note prices alternative proofs only.

## Shared state and coverage

For the fixed endpoint (q,r) and fixed caps, a state is
(i,j,M,eta,g) with j = h - min i 7 and reverse position 128-g.
It is independent of the 21 output columns. A terminal pays the
profile's j-th level, with absent coordinates read as zero. The other
option is a unit carry from gap g+1 if g < 128. The common checker
at scale one covers those options. An empty row permits zero.
Each profile must occur at its actual gap, which is below 129.
Selecting a low bin sees only profiles above or at that low. The
truncated zip can drop an entry and cannot increase its upper bound.
The column coefficients are nonnegative. Round up only after summing
the products for one i, with the unchanged denominator. Preserve the
zero row, short contribution, marker choice and triple case.

LateWeighted must separately derive a bound from each original signed
price, and LateDirect must cover its own choices. Neither follows from
the sieve's nonnegative coefficient argument. In particular, checking
a terminal equal to an existing price can leave its complete original
producer reachable.

## Structural cost of checking

With n(q) the number of tuned endpoints in Uniform2752InteriorGrid.py
for simple=False, the values for q from 4 through 28 are

    1 1 1 1 3 4 4 5 7 7 8 9 8 10 10 12 13 13 12 12 12 12 12 12 11

They sum to 200. For positive i through q there are 8 - min(i,7)
active h values in 0 through 7. Thus for cutoff t the number of
endpoint and coordinate pairs is

    A(t) = sum_q n(q) * sum_{i=t..q} (8 - min(i,7)).

A dense schedule checks 102 keys per pair, 129 rows per key,
128 carry choices per key, plus one payment per surviving profile.
A naive filter at every row scans a profile list of length at most
129. Sharing between columns is assumed. Counts exclude bin formation,
profile evaluation, rational arithmetic and proof elaboration.

| t | A(t) | keys | row checks | carries | filter visits at most |
|---:|---:|---:|---:|---:|---:|
| 1 | 8,106 | 826,812 | 106,658,748 | 105,831,936 | 13,758,978,492 |
| 12 | 1,753 | 178,806 | 23,065,974 | 22,887,168 | 2,975,510,646 |

These are loop counts for that schedule. They do not estimate elapsed
seconds, kernel memory or a lower bound on all implementations.

## Collapse at the only tested nontrivial zero-excess cutoff

For i ≥ 12 use a constant potential per key equal to the maximum
payment over its profiles and zero. By reflexivity every carry holds.
Each payment is at most the maximum by membership. One maximum fold
per key therefore suffices, with at most 23,065,974 profile visits and
no checked carries. Factor that constant out of the low sum using
distributivity. The grouped coefficient must still equal the sum of
the original coefficients. A proof of this equality that imports the
old witnesses cannot claim any of their bytes.

The 9,704-band integer replay in SieveGapEnvelope2752 gives zero
additional μG for this comparison. Moving the cutoff to 7 gives
2421.998242412 μG, exceeding 2413.35 by 8.648242412 μG under the same
sufficient test. That does not rule out sharper comparisons.

The affected indices 12 through 28 total 24,225 raw bytes at 91a2f80a1.
RetainedFrontGaps.shape0 through shape33 and RetainedFrontWalkFast.keyArr
keep the exact bins. Thus the exclusive deletion is zero even before
replacement cost. A simultaneous front replacement could at most
remove that measured source subset from this line item. Other interior
data need distinct consumers and independent estimates. Do not add a
share of the original 11 MB family to LateDirect or LateWeighted on
this evidence.
