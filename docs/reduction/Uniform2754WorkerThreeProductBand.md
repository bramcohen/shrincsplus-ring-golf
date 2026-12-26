# The two Product grids with separate lane integers

**Independent arithmetic check, unrefereed.** This checks the
terminal data in [Quiet helpers](Uniform2754WorkerThreeQuiet.md)
and the two orders of clipping in
[Product steps](Uniform2754WorkerThreeProductSteps.md). The domain is
6≤q≤27 at u=16 and 9≤q≤26 at u=32. The 44 aligned cells, the
physical assumptions and certification of individual Lean receipts
are outside this calculation.

## 1. Direct terminal counts

Fix the target at site zero two turns before the end. Use the
255 entries of `guard` in the
[alphabet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Alphabet.lean), each with four direction
choices. The three digits of each entry have sum 22. In the
16-bit encoding the first two occupy four bits each and the
last uses the remaining byte. For the side law take each
noncentral start whose two-step children meet {0,1,2,3}.
The six starts modulo 2049 are 512, 513, 1024, 1025, 1536, 1537.
Thus a center has 1,020 labels and a side has 6,120.

For each helper column store the set of labelled targets it
misses on each of four tests. Use S, T, R∨X₀ and R∨X₁ from
[the guard event](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsGuard.lean). This is
equivalent to S, T and R∨(X₀∧X₁) after taking the union of
helpers on each test. A pair misses a test on the intersection
of its two sets. Take the union of these four intersections.
Subtract its size from 1,020 to count passed targets. Give a
lone helper a dummy second column missing every test everywhere.

For each fixed target and subset I of tests, let a_I,b_I
count center and side labels missing all tests of I. For
k centers and t sides the number of ordered passing tuples is

    Σ_I (−1)^|I| a_I^k b_I^t.

Sum over targets and divide by 1020^(k+1) 6120^t. This gives
the 16 means for 0≤k,t≤3, checked also by OR convolution in
[EarlyWords](scripts/Uniform2754WorkerThreeEarlyWords.py).
For the three exceptional pairs of counts, the histograms
from intersections give the same means.

| Centers | Sides | Ordered tuples | Occupied hit counts | Minimum | Maximum |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1,020 | 4 | 1 | 4 |
| 2 | 0 | 1,040,400 | 293 | 1 | 313 |
| 1 | 1 | 6,242,400 | 293 | 1 | 313 |

[ProductColumns](scripts/Uniform2754WorkerThreeProductColumns.py)
reproduces every mean and histogram count at the
[common](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommon.lean)
and [pilot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCell6_16Defs.lean)
definitions. The same labelled hit counts are the objects in
[GuardHistLink](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPGuardHistLink.lean).

## 2. Conditional fees by moments

Use the lane constants from
[Product root §5](Uniform2754WorkerThreeProductRoot.md#5-units-in-the-two-published-grids).
For a histogram of x hits put y=x/1020 and take its empirical
mean with multiplicities. At θ>0 the fee is

    E[y² [y≤2θ]] / (4θ) + E[y [y>2θ]] − θ Pr[y>2θ].

For the positive part use E[y [y>θ]]−θ Pr[y>θ] at its own
threshold. Each expression needs only prefix sums of counts,
first and second moments in sorted order. At other count pairs
use the mean times the value at one, with mean one if either
count is at least four. At θ=0 use the mean itself. Multiply by
2^244 and round up. The two thresholds differ. One cannot infer
an ordering of all the conditional entries from the final sums.

The arrival weights are the coefficients through degree three of

    (D−1920+1920z)^h (D−480+480z)^w (D−240+240z)^f,    D=79872,

where f counts the free labels. The last bucket is D^(h+w+f)
minus those four coefficients. Take the dot product with the
five rounded amounts, divide by 2^204 D^(h+w+f) and round up.
This is the terminal page in units of 2^(−40).

[ProductGuard](scripts/Uniform2754WorkerThreeProductGuard.py)
checks 47,775 conditional amounts per grid and 1,210 arrival
distributions. Across the two grids 36,906 fee entries are
smaller than the corresponding positive-part entries, 4,614
are larger and 6,255 are equal. All lane-zero entries agree.
The digest of the joint table, indexed by (q,k,r) with the five
fee amounts followed by the five positive parts, is

```text
455a7ca45ddd6fba42f9a436e13f1979b36e2b3272185686103b7dc5371d0cef
```

## 3. Why the ledger reads agree exactly

A stronger conclusion holds for the two clipping orders in
[Product steps §8](Uniform2754WorkerThreeProductSteps.md#8-backward-comparison-and-the-two-grids).
Fix a grid and use the same amounts, quotas and rounding in both
recurrences. Then at each detailed root the two values are
**equal at every initial lane 0 through 18**. No comparison of
the two terminal grids is needed for this identity.

Indeed, if F>0 then F/N≥1/N. The largest bin of positive weight
in the dyadic split has index at most ⌈log₂ N⌉. At the endpoint
of a dyadic interval any larger bin has zero weight. For F=0
all bins vanish. The number of sends is at most the number of
activations, and the σ shift is nonpositive. Taking prefix
maxima over the marked profiles preserves a common upper limit
on the support because every prefix is constant beyond that
limit. Upward rounding of equal prefixes also leaves them equal.
Thus the successive rank shifts through blocks 0,1,2 are at
most 8,8,11, using 255,255,1445 respectively.

Lane zero stays zero. From a positive lane at most 18, the
input to block 3 is at most 18+8+8+11=45. The additional shift
from the four quota weights is between 0 and 3. It cannot
trigger an upper clip before applying the rank shift. That is,

    cl(cl(r,v),h) = cl(r,v+h)     for 0≤r≤45 and 0≤v≤3.

Every other block has v=0. The first-failure payment is
independent of the lane. Consequently every child read under
the indicated root agrees and so do the rounded root values.
This covers the mean at 0, the width-16 read at 16 and both
width-32 reads at 16 and 17. Roots above eight use the same
linear scalar value throughout.

## 4. Checking both recurrences

[ProductSelection](scripts/Uniform2754WorkerThreeProductSelection.py)
computes the selection coefficients by integer binomial
convolution. For the failures, with R=A/B, ρ=40/39 and
g=111/100, the numerator term for t,l includes

    [z^t] (B+Az)^(n−w) (1+2z)^w · binom(h,l) · 400^l · 111^(h−l).

It multiplies the full integer radius at m=t+l. The common
factor remaining after summation is

    40^n · 111^(2x+2y) / (B^(n−w) 39^n 100^(h+2x+2y) 2^(4+12j)).

This gives the payment of
[Product scalar §4](Uniform2754WorkerThreeProductScalar.md#4-first-discard)
rounded up in one operation. For retained selections the script
multiplies the rate, refund, chord and quota fractions before
taking the ceiling at 20 bits.

[ProductPage](scripts/Uniform2754WorkerThreeProductPage.py)
uses ordinary unbounded integers for individual lanes.
At block 3 it evaluates the rank sum on 0,…,51. When applying
the quota to a positive lane r it takes position min(48,r+v)
in one calculation and r+v in the other. The actual successors
in the rank sum always have lanes at most 48. A flat term at
any position uses the lane-zero successor. Both calculations
use the same child pages from block 4 on. The comparison checks
monotonicity of each rounded vector through 48 and compares
both vectors at every root.

[ProductBand](scripts/Uniform2754WorkerThreeProductBand.py)
regenerates the detailed rows, linear survivor counts and all
radii. It uses no imported table of Product prices. The optional
comparison checks each pair of rationals at the published
[fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidatePinnedBounds.py) and
[positive-part](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateOrdinaryTables.py) grids.

| Check | Result |
|---|---:|
| Product cells | 40 |
| Grid and cell pairs matching both rational outputs | 80 |
| Detailed root entries, both grids, 49 lanes | 31,066 |
| Entries where the earlier clip gives a strictly higher cost | 15,267 |
| Entries where the earlier clip gives a lower cost | 0 |
| Changes to any of the final reads | 0 |

The detailed count includes both grids and
6+7+20·8+18·8=317 roots per grid. Each record for the digest
has key (q,u,mode) for mode 0 fee and 1 positive part. Its
fields are reduced numerator and denominator for the early
clip quote, the mean and the combined clip quote, then the
number of changed root lanes, the greatest integer difference
at a root, and the number of distinct page arguments evaluated
in that comparison. For both digests use sorted keys, decimal
integers with a single space between fields and LF after every
record. The page digest is

```text
1b0467867018d109d5d27cfbf9b6f712c0c702c240cecd588e02f54140b2c91e
```

## 5. Replay

Use Python 3.11 or 3.14 with assertions enabled from this
directory. The default commands use the guarded alphabet in
the public checkout and check the digests.

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductGuard.py
python3 -IB scripts/Uniform2754WorkerThreeProductBand.py
```

To check the common and pilot guard definitions, the two public
terminal generators and the two published grids as well, use the
[combined receipt commands](README.md#regenerating-inputs-for-two-optional-checks)
to produce the two files in `$out`. Keep that variable for the
second command here.

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductGuard.py --compare ../..
python3 -IB scripts/Uniform2754WorkerThreeProductBand.py --grids "$out"
```

These are checks of exact arithmetic. The corrected
[common prefix condition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/8aa0fb1bf5c1ac4c396b19a3c429985e216dc7d1/src/Uniform2752FinalPCstDefsV2.lean)
belongs to the separate physical comparison. The
[replacement radius tables](Uniform2754WorkerThreeProductScalar.md#7-the-replacement-tables)
pass the independent source check. Each cell still needs its
own verified receipt.
