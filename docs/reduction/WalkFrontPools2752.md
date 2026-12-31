# Pool front panels of the Walk contraction

Use the upper ranks at threshold 6, shift 5 and hot cap 1 of
SourceRankEnvelope2752 and SourceHotCap2752 at 16e20263b.
This note gives another one-sided comparison with the source,
independent of whether pooling increases the *previous upper*
calculation. It leaves the three widths separate.

## Which coordinates can be shared

At fixed q and c=k+e+l use the groups in
[HighWalk](scripts/Uniform2754WorkerThreeHighWalk.py) and
[WalkBill](scripts/Uniform2754WorkerThreeWalkBill2752.cpp).
The original group has r paid positions, first date d and upper
mask m. Keep the low and high front tables separately. At a
chosen c cutoff and above, merge groups with equal

    (c, [r>0], [d≤1]).

Thus at most four remain per such c. One may refine this key
by retaining d (mode 1) or the minimum supported front degree
over both tables (mode 2). Mode 0 is the displayed key.
Below the cutoff retain all groups individually.

Within each merged group take the coefficientwise maximum of
the already constructed front tables, treating missing entries
as zero. Separately **add** all target weights at each
(k,e,l,off,s). Preserve the distinction between zero and positive
r for the rear, and use 0 or 1 respectively only as a lower
bound for r in the survivor loop. The indicator of d≤1 chooses
whether the older cold count participates. Do not erase that
indicator. Every target has s≤c−r, so the enlarged loop
contains the original support and introduces no target by itself.

For fixed target and rear key all uses of the front table in
the price are positive linear maps followed by a monotone
ceiling. In detail the overlap coefficient, slot powers, rear
rates and terminal prices are nonnegative. The high test uses
the degrees of the individual front and rear terms. Pooling
the tables separately preserves this test. Rear tickets use
radius 4 for r>0 and 2 otherwise, including the isolated keys
at the unchanged s+p. All further dependence on r,d,m in
the ticket itself has already been evaluated in the original
front. The hot and cold choices are unchanged at fixed key.
Thus the common tariff bounds each original tariff individually.
Multiplying by the matching target weights and adding proves
domination, including when two different masks contribute to
the same target.

For e+l≥6 apply the broad bound **to the sums** of weights
at fixed target, by maximizing over splits and k after the
factor 2^(−5(e+l)) as in SourceRankEnvelope. For e+l<6 keep
each weight sum. This order is essential. Taking a maximum
over uncombined duplicate targets in a merged panel could
lose a factor of two for two identical unit targets. The
driver combines normalized mantissas with a common binary
exponent, then rounds the sum upward. For the front maximum
the exponent and mantissa are ordered lexicographically since
nonzero input mantissas are normalized. All arguments use
only original demand support.

## Replay

Use the scripts tree of 16e20263b66ee82e459e610b0eb725df6083e9d2
for the first argument of the [driver](scripts/WalkFrontPools2752.py).
For example in a fresh temporary directory extract the tree
with git archive, then from the repository root run

    python3 -I -B docs/reduction/scripts/WalkFrontPools2752.py "$tree/docs/reduction/scripts" 12 6,0 4,0 4,1 4,2 8,0

Here tree denotes the extracted root. The original unpooled
load-12 upper under the 6/5 and hot-cap choices is 599884388
billionths of a μG, already 275219 above the installed width
sum. All excesses below refer to the installed sum.

| cutoff | mode | groups of 314 | new sum | excess |
|---:|---:|---:|---:|---:|
| 6 | 0 | 169 | 599938156 | 328987 |
| 4 | 0 | 103 | 604611759 | 5002590 |
| 4 | 1 | 131 | 602096636 | 2487467 |
| 4 | 2 | 148 | 601621980 | 2012811 |
| 8 | 0 | 241 | 599885737 | 276568 |

SHA-256 of the five result lines beginning with the load
number, with LF, is
`26e46cd820b7c8ac97363c9115801ae474668795195a97768209998b0fbb35ec`.
The corresponding five panel count lines have SHA-256
`0034e1451e21276ce615b0ac4b860df88b81112df11abe8410292e3bca537757`.
The replay used a cached load input. All five transformed
inputs were also compared byte for byte with the driver.
These checks report integer upper evaluations. They do not
establish a combined time or price bound for all loads.
