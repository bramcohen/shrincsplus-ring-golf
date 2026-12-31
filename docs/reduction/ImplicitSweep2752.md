# A ninth sweep endpoint in the same byte

Against a tight split, both special endpoints and 624 brackets,
use the 239-bracket schedule below and remove special endpoint
20. The combined change buys **10891 ticks**, saves **1973 s**
in the two-pass model and saves **264134 B** with one 4096 B
interpreter allowance. No change to the target or image. These are
paper estimates subject to the same physical coverage and per-row
checks as HeavyTrades2752 at b2173cee2. No Lean run is claimed.

## Encoding and proof obligation

ReaderSweep2752 at 1b319c298 uses an eight-element list with 29
mandatory. Its last bit is always one. Use bits 0 through 7 for
1, 2, 3, 4, 5, 6, 8, 13 respectively, in that order. Append 29
unconditionally. This frees one position for 6 with no change to
the 78-byte raw mask table. In particular byte zero denotes the
single interval ending at 29. The number of brackets is 78 plus
the sum of all population counts, including for byte 255.

With the existing range and live guard use sweep_sum_of_rows of
ReaderSweep2752. The new per-row assertion is

    2^20 * 10^6 * weightW k q * unionProb k q ≤ T k q

where T is the ceiling of the weighted directed sum with the
decoded list and one spill. For clarity, after the fixed initial
correction let X be the maximum exit count over the first nine
blocks on a surviving history. For any decoded list, take the
least index with X at most its endpoint. Such an index exists
because X ≤ 29. For the first endpoint allow zero. For every
later one the test is precisely p < X ≤ e for successive p,e.
These classes are disjoint and exhaustive. Bound each by its
endpoint tariff, using e also at the subtracted lower evaluation
at p. More explicitly the sum with that fixed tariff on X ≤ e
equals the sum on X ≤ p plus the desired class sum. An upper
bound for the former minus a lower bound for the latter therefore
suffices. For the first class subtract zero. The bound at 6 uses
the same parameterized upper and lower comparisons as at 5,
including the width-16 adjustment. The last two blocks always
keep the permanent bound 29. Add the spill once and take the
ceiling after summation and nonnegative weighting. Summing the
row inequalities with the shared guard proves the required total.
The numeric comparisons for the specific tariffs remain necessary.

## Searching and checking

For each row start at predecessor zero with cost zero and length
zero. To reach e in j steps extend every earlier p at length j−1
by the directed difference above and minimize. Induction on e
works since deleting the last edge recovers exactly one such
prefix and the added cost depends only on p,e and the fixed row.
At 29 the monotone ceiling permits retaining just the minimum
for each length. For a prefix of rows and integer total length n
minimize the sum of rounded row costs over the last row length
and all previous choices of complementary length. Induction on
the number of rows proves this second recurrence. Ties may be
resolved by the smaller mask or byte string. Neither optimality
nor the tie rule is needed for checking any emitted witness.

Run `python3 -I -B docs/reduction/scripts/ImplicitSweep2752.py`.
The first line hashes the 702 records in increasing width, load,
length order. Each line has those three integers, ticks and byte
in decimal separated by single spaces with LF. The digest is
`f37c2588e50fe6a9e270f54345f7e1485471fe5b742b93322d6ed40c40e9bace`.

Pass the following hex strings as arguments to the same script to
replay the schedules through the original bound function without
calling either minimization. The order is 239 then 235 brackets.

    ffd7d6caa4a4909090a0a0a0a0a0a08080808040404040ffffefdfd6aaa4a4a490a0a0a0a0a0a0a0a0a0a04040404040400044444444444040404040404040404040404040402020202020000000
    efd7d6caa4a4909090a0a0a0a0a0a08080808040404040ffffefded6aaa4a4a490a0a0a0a0a0a0a0a0a0a04040404040400044444444404040404040404040404040404040402020202000000000

| Count | Width 16 | Width 32 | Width 64 | Total ticks | Two-pass s |
|---:|---:|---:|---:|---:|---:|
| 239 | 1264341 | 3900227 | 108854 | 5273422 | 417 |
| 235 | 1276530 | 3912980 | 135221 | 5324731 | 409 |

The replay uses the same directed arithmetic as the search but
recomputes only the selected brackets. The model charges the ceiling
of 2(2N−78)9900/19000 seconds. It assumes the decoder appends one
constant in place of the old final bit test within the same allowance.

## Compatible purchases and spends

At 287 brackets the new grid buys 5335126 − 4988286 = 346840
ticks against the old grid. Spending 5324731 − 4988286 = 336445
of these to shorten to 235 leaves 10395 ticks and saves 517 − 409
= 108 seconds with unchanged mask storage. This comparison remains
valid with endpoint 20 already removed at the independent special
cell. Do not charge or credit that removal again.

From 624 instead buy 5284316 − 5273422 = 10894 ticks by using
239. Spend three of them at load 29 as in HeavyTrades2752,
with the simultaneous split accounting of ReaderTradePairs2752
at 9eca18d81. The sweep covers loads at least 46. Its cost change
is disjoint from replacing the two special brackets by one.
Time saved is 1220 − 417 + 1170 and source saved is 268230 − 4096.
The revised quote is

    109 × 4002 / 4379 + (5273422 + 388974389 + 9278170 + 236771465) / 1048576.

This assumes that the omitted rates have no remaining consumers
and that the common interpreter suffices. It replaces the earlier
sweep options, including extra cuts, in full. Only the fixed-load
29 saving survives independently of the new grid.
