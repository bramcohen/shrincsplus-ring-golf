# A smaller late page certificate

## Approach

Use the [rate banks](LateDirectRateCache.md) and the
[missing-entry test](LateDirectPages.md) at 2,752 bytes. Keep pool
entries and the following fine rows. Each omitted positive row can
be computed from the very next stored page.

| Block | Ages stored |
|---|---|
| 0 | Evaluate opening directly |
| 1, 2 | 1 and 3 |
| 3, 5, 7, 9 | 1 |
| 4, 6, 8 | 1, 2 and 3 |
| 10 | 1 and 3 |

A reset to age one always reaches a stored row. A transition increasing
the age from one to two at an odd block reads a stored even row,
except that block ten has no continuation. An even parent reading
an omitted odd row has all of the next even page available, with
the same exception at ten. In particular, the age-three rows at
block nine can only need ages one and three at ten. These observations
motivate the placement. The marker test must still verify every call.

Processing rows in groups makes recomputation cheaper. For an age
one parent, group by x, the ceiling of z/4 and the first tag. These
fix y, z and the inherited tags of the age two successor at each new
total. For older parents group by x, y and their first two tags.
The age three successor depends only on those fields, the new total
and the outcome of the rate channel. Grouping affects cost only.

## Estimate and representation

Run `python3 -I -B docs/reduction/scripts/late_direct_interleave.py`.
Keep the ordinary grid rounding. At stored rows round the resulting
positive integer in grid units up to the following number of significant
bits. Use the same leading-bit convention as for the rate bank.

| Load | Significant bits |
|---|---|
| 7–9 | 4 |
| 10–12 | 5 |
| 13 | 6 |
| 14 | 7 |
| 15–16 | 8 |
| 17 | 9 |
| 18–20 | 10 |
| 21–22 | 8 |
| 23 | 7 |
| 24–26 | 6 |
| 27–28 | 5 |

All 66 openings pass, with minimum margin 1,844 ppm at load 21.
The high total is 670,097,101 ticks. Add 16,334,585 low direct,
89,609,654 projected and 384,789,314 incomplete for 1,160,830,654,
leaving 38,740,290. This estimate still uses the rounded terminal
rates and needs the invoice comparisons.

Normalize z to the ceiling of z/4 at age one or two. Restore it by
multiplying by four and clamping at n−k−x−y. The script checks this
round trip, including each final partial interval. Add a two-bit class
to the previous 26-bit key to separate block one and block two age
three from the common set. The 12,055 normalized keys use one shared
displacement dictionary, including a permutation that orders the rows
by class, flag, age, k and first load. For each flag, age and k encode
the interval of ranks from the first to the last occupied entry.
Subtract one less than the smallest code in that interval so that
zero denotes a hole. A 64-bit header stores first rank, length,
bit width, base and starting bit in 14, 10, 4, 17 and 19 bits.
Break the payload at 8,192 bits with 16 overlapping bits to read a
field spanning two blocks.

The packed replay recovers all 767,059 stored values. The directory,
headers, overlapping blocks and pool streams occupy 2,064,403 hex
digits, counting 24 for the four dictionary parameters. This excludes
Lean declaration and proof overhead and the existing rate banks.
The shorter representation has a higher charge than the full-page
estimate, still within the original per-cell ceilings.

## Proof for two consecutive steps

At the successor of a checked row fill any holes with one computed
step on the marked second successor. For matching stored states the
two prices agree. At a hole relate the raw continuations by the
marker relation with parameter C. If the ordinary inequality holds,
monotonicity proves it for both ceilings. Otherwise the numeric raw
continuation is at least C. Its charge is then at least

    roundUp n (upward C (scale u b n 1)).

Use this latter quantity as the marker threshold one step earlier.
At block ten the two computed steps coincide. Thus the raw check
against the reduced threshold forces an ordinary upper bound on
every demanded row, including rows computed one level deep. No
assumption about the reachability of unstored rows is necessary.
