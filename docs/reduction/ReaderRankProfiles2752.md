# Generate the retained rank profiles from four alphabet words

W19.21 addresses Uniform2752RetainedRankPacking at b24ab5a60,
separate from the ArithmeticData trees of W19.20. Replace the
64 data literals and 64 index literals with a generator. Keep
the small k arguments and all 64 checkProfile decisions.
This supplier lies outside the initial two-root S projection.

## Computing the five factors

Use the representative values z = 0,1,2,8 with the lookup
words top, second, middle, last in Alias29Alphabet. The counts
N are respectively 255,255,1445,2025. Index comparators by
positions q, not by distinct values. Let y(q) be word q split
into four little-endian nibbles. Build masks A(d,v) for d<4
and v<16 whose bit q is set exactly when y(q)[d] < v.
Use N low one bits for U.

For a target t and missing set D, compute factor r for each
0 ≤ r ≤ 4. Start with bits=U and low=0. For d from r through
3 inclusive, perform one of these two updates.

* If d belongs to D replace bits by its intersection with
  A(d,t[d]).
* Otherwise add popcount(bits) times 2^(3+r−d) to low.

At exit put high = popcount(bits) times 2^r. Pack the factor
as low + 65536*high.

Before iteration d the set of indices represented by bits is

    {q < N | ∀ j ∈ D, r ≤ j → j < d → y(q)[j] < t[j]}.

This holds initially since the range is empty. Extending by
d adds exactly the stated test when d is missing, otherwise
no test. The count is therefore rectangular z (cut D t r d)
by cut_eq. When d belongs to D the exitCount contribution is
zero. Otherwise 8 / 2^(d−r) = 2^(3+r−d). Induction shows that
low sums exactly the processed exitCount terms. At the end
high gives the coefficient of B in fastForm B D z t r.
At r=4 the loop is empty and high is 16*N.

The sum of the four possible exit multipliers is at most 15,
so low ≤ 15*N. Also high ≤ 16*N. Both are below 65536. The
32-bit factor can therefore be recovered by slicing at bit 16,
and readFactor produces low + 2^800*high, even though the
stored high coefficient was shifted only 16 positions.

## First occurrence indexing

Combine the five factors at offsets 32*r in a 160-bit key.
Scan the N target positions from zero, caching the key by the
16-bit target word. Maintain a map of distinct keys to their
first-occurrence indices and an array of counts. For a new
key assign the current array length, append zero and then
increment the selected counter. Append each selected index
to the output in a 12-bit field at offset 12*q.

After q positions, the map lists exactly the distinct keys of
the prefix in first-occurrence order. Its counts are the sizes
of their inverse images in that prefix. The packed index word
contains exactly the chosen indices so far. All three assertions
hold on the empty prefix. The old-key case changes only one
count and appends the associated index. The new-key case adds
the next index with count one and appends that index. Since
q ≤ N < 4096, no count or index overflows a 12-bit field.

For index j store count[j] + 4096*key[j] at offset 172*j in
data. All fields fit by the preceding bounds. Projection gives
the five required values of readFactor for each target and
the index is below k. Summing 4096^j over all recorded target
indices equals the sum of count[j]*4096^j over the table,
by the inverse-image invariant. These are the two checks in
checkProfile. No ordering of a hash map is required. Emit
entries by assigned index.

## Exact pilot and cost

Run scripts/ReaderRankProfiles2752.py from the repository root.
It derives the profiles solely from the alphabet words, then
checks the original k, missing set, representative, data and
indices. All 128 integers matched. The 63680 positions need
16064 distinct target evaluations across cases with caching.
There are 4953 table rows in total, maximum 323 in one case.

Use one reified pair per case at elaboration, with both names
projected from it. Keep the original checkProfile, including
verifyWords and the histogram equality. No trust in the
producer or speedup of those checks is assumed. In particular
verifyWords already shares adjacent equal pairs.

The data literals use 213075 B and the indices 179152 B.
Reserve 42227 B of their sum for the generator, bounded chunks,
imports and call sites. Estimate 60 additional CPU seconds
for 64 reifications pending a timed build and peak measurement.
This leaves 350000 B net if this supplier is retained. Returning
to the literals buys back the extra generation time. Count
only once across revisions that share RankPacking.
