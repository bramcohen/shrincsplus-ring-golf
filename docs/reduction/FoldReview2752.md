# Four candidate suppliers for the fold

Read-only review against d74750926. Sizes are raw bytes of the four
standalone candidates. This evaluation grants no build or ledger credit.

| Module | Intended replacement | Bytes or CPU saved | Δ μG | Verdict |
|---|---|---:|---:|---|
| Uniform2752RetainMajorant | Full tag triple in the natural Walk | 64 to 8 tags for three occupied ages, +36,319 B standalone, no measured Lean saving | +33.157333101 at q=16–28 | Keep full tags unless funded |
| Uniform2752SignSheet15 | Signing quote powers and 15-level numeric witness | 0 B currently, even removing a 5,663 B table for 40,457 B costs 34,794 B | 0 | Extract the numeric certificate at the existing Sheet |
| Uniform2752HM1Balance | Interior prefixes and Walk repeated pushes | 0 s booked, +16,903 B. Walk sample saved 4.33 Python CPU s at q=15 | 0 for exact pushes and replayed pair ceilings | Use [ordered pooling](InteriorPool2752.md) for the joint bill |
| Uniform2752ExposedRowsAdjusted | RowsPremiseSchema in exposed resampling | 0 B credited, +28,392 B standalone | 0 | Reject the universal installed requirement, check supported fibers |

## Retained walk

The four counts agree with the common Window. Replace a tag by 2
exactly when its bucket is occupied and its tag is nonzero. On fullStep
the new first bucket has size a−s and the new hit. The second copies
the former first. The third retains the former second only up to
min(y,q−x−a), clearing its tag at zero. Applying the occupancy test
before or after these copies agrees. Thus this is an exact transition
projection. Prices are upper bounds. For example one Z slot with tag
1 becomes tag 2, increasing the early factor from 2 to 4 in units
den/2048. At zero, one, two or three occupied buckets the tag counts
go from 1,4,16,64 to 1,2,4,8 respectively.

The proposed trueWalk discards its incoming hb at each successor.
Its W b k cannot by itself model the separate initial, seen-false-bit
and seen-true-bit modes in WalkBill. For a one-step test take q=k=0,
unit input, unit terminal and one nonzero weight of 1 in one mode
and 2 in the other. The answers must differ, whereas trueWalk
returns the same answer for either input bit. Index W by the mode
and use the outgoing bit to select the next seen mode. The same
induction works since both walks compare identical modes pointwise,
using nonnegative weights, coefficient domination and the projected
successor. The terminal comparison still needs the actual terminal
functional, including the admission factors and legal maxima.

[WalkBill](Uniform2754WorkerThreeWalkBill2752.md) supersedes the
103.713903664 figure. The corrected 6–28 width sum is 113.464697411,
including 105.868946228 at 16–28. Multiplying the latter by 1.39
would forecast +41.288889029 μG. This is a sensitivity calculation
only. Neither the old ratios nor their extrapolation certify the tail.
The corrected replay changes every positive tag to 2 at entry and
after each hit. It bypasses young, which only handles start tags
0 and 1. It retains all three modes, the same guide, the RefinedGate
spares and the ordinary width ceilings. At q=6 it gives 297565
against 232209 and at q=12 it gives 741831515 against 599609169,
in billionths of a μG. Compare prices before adding the unchanged
paid low-load allowance.

### Corrected tail replay

At loads 16 through 28 the 39 projected width ceilings sum to
**139.026279329 μG**, a ratio of 1.3131922465 to baseline.
Leaving every lower load unchanged gives 146.622030512 μG for
6–28 and **148.004550080 μG** including the paid loads 3–5.
The extra 33.157333101 μG needs independent funding.

| Load | Full | Projected | Increase |
|---:|---:|---:|---:|
| 16 | 4,577,893,331 | 5,684,368,584 | 1,106,475,253 |
| 17 | 5,852,787,859 | 7,306,525,544 | 1,453,737,685 |
| 18 | 7,267,472,297 | 9,142,196,622 | 1,874,724,325 |
| 19 | 8,447,677,820 | 10,802,211,439 | 2,354,533,619 |
| 20 | 9,528,364,816 | 12,196,011,949 | 2,667,647,133 |
| 21 | 10,463,003,838 | 13,824,023,756 | 3,361,019,918 |
| 22 | 10,651,948,268 | 13,921,506,137 | 3,269,557,869 |
| 23 | 9,743,584,476 | 12,675,781,648 | 2,932,197,172 |
| 24 | 9,469,675,749 | 12,757,284,140 | 3,287,608,391 |
| 25 | 9,009,925,063 | 12,258,178,916 | 3,248,253,853 |
| 26 | 6,951,793,842 | 9,094,293,567 | 2,142,499,725 |
| 27 | 7,952,519,518 | 11,158,782,942 | 3,206,263,424 |
| 28 | 5,952,299,351 | 8,205,114,085 | 2,252,814,734 |

Units are billionths of a μG. Recomputing the width prices from
all 39 raw pairs reproduced the integers. The 13 walk lines in
ascending order, each terminated by LF, have SHA-256
`834fd5cfe3063c094a4c3b2cefa90d55e06af928edff6b8619c7cebcd4b2b26d`.
A fresh run through the published --input interface at 17 also
matched its line byte for byte.

## Signing

The table size is from tables/EXCLUDED.csv. Alias29Signing is already
excluded. Alias29Powers also serves Retry, SearchRates, Uniform2754Calls
and Uniform2754ChainServiceNewCap. Removing its import requires
replacing all still reachable consumers. Even crediting the whole
4,195 B Powers file as well would leave 30,599 B of additional source.
The Sheet fields match SignLogCapMomentFlow2752 at d4afffb0a.
Reuse that type and flow and extract the upward powers, quotes and
level checks. The terminal inequality 65517.501596 < 65536 still
requires the scan and owner laws at those same quotes. Signing moment
headroom cannot be spent as forgery μG.

## Interior and pushes

For denominator 2, a one-entry identity matrix and two source vectors
[1],[1], the sum of rounded values is 2 and the pooled answer is 1.
Hence an upper bound on the pooled answer does not imply the separate
obligations. Even without rounding, advRow in Uniform2752InteriorBandValue
has a maximum. Take just its t coefficient equal to 1 and send child
pairs (1,0) and (0,1). Again the separate sum is 2 and pooling gives 1.
A replacement would need a direct proof on joint exact paths before
rounding and a valid treatment of separate maximizing choices.
LowBillDimensions2752 at 0c7ff8993 uses 9,704 selected cases and
391,919,734 dense products. Its 3,919 s at 10 μs is a scenario.
Scaling a different 21,114-case baseline by 51/52 does not measure
a saving here.

For a fixed push P, expansion of the descending accumulator gives
the sum of P^m applied to each source by additivity, including degree
truncation. This reduces M(M+1)/2 applications to M per split.
[RetainDelta](RetainDelta2752.md) already specifies Horner. For the
older MenuRows.cook benchmark use both near and far first calls,
pad 170, all d < 4, k ≤ q and μ ≤ min(k,8). At q=15 the 434 distinct
calls agreed as full coefficient maps. Push calls fell from 927805
to 240641 and input entries from 23924854 to 11362429. One Python
process measured 11.97 versus 7.64 CPU seconds. This excludes Lean
and the remainder of the Walk.

## Exposed rows

For the actual installation see [InstalledRowsTest](InstalledRowsTest2752.md).
Refilling from the same answer table recovers any y, so the requested
universal factorization forces key independence at fixed y. Use the
[supported fiber criterion](PhysicalRows2752.md) with the physical
observation and joint law. The following abstract test by itself
cannot justify adoption.

Fix install and exposed at the intended experiment before asking for
the installed premise. For a constant installation, one raw Boolean,
fixed key and fixed residual answers, let the top decision read the
raw Boolean. Identity recording satisfies the weak schema. Both
installed observations coincide, so the stronger premise would
force true iff false for this pair. It has genuine content. It still
permits arbitrary use of the residual answers. For example a decision
reading y at one exposed coordinate can ignore the observation and
use that argument alone. If residual access is meant to be restricted,
mask it or prove dependence only on the permitted coordinates.
The forgetful bridge explicitly pairs the observation with the answer
table. Consume the installed equations directly wherever exposure is
needed and require the four concrete factorizations and joint law.

At q=28 the same first-call sample had 720 distinct calls with
identical maps. Calls to push fell from 730541 to 208084 and input
entries from 100340364 to 42802173. The sample took 60.27 versus
35.99 Python CPU seconds, a saving of 24.28 s.

Correction to the initial samples above, now reflected in the prices.
At block seven a start bypasses the ordinary start conversion, so its
third tag must be doubled immediately. Leaving it at 1 on this path
gave 297494 and 741559022 for loads 6 and 12. Use 297565 and 741831515.

## Reproduction

Run `python3 -I -B docs/reduction/scripts/FoldReview2752.py 6` for
the counter comparison or substitute 15 or 28. Add `--clock` to time
both loops on the current host. The original timings used the same
loops in MenuRows.cook instrumented at push. Check operation counts
across hosts. Add `--walk` for the projected replay instead. This
generates the HighWalk input stream, which is expensive at large q.
Alternatively supply `--input FILE` with the corresponding unchanged
stream from HighWalk.output. The walk line gives load, baseline total,
projected total, the three width prices and the SHA-256 of the three
mantissa/exponent lines. The tag stride skips the unreachable tags
1 and 3. This implementation keeps the old allocated index range.
The q=6 walk digest is
`1be08708be491430c42c5808c87ec9ba0a3c12c69b68f0a8828a3700a5092e70`.
