# Same-state offset comparison at 2,752 bytes

## Quantity

Use [RetainCost §2](RetainCost2752.md). Set W = sharedRaw.expand,
X = W.shifted and Z = Temperature.joint W, ignoring their unused
width argument. Let P be Adjusted.directPrice at unit 2^500 and
let Δ = P(X) − P(Z), all in µG. Both evaluations use the same
states, no prefix clipping, no hot relaxation, no envelope and no
cash ceilings. This is a numerical replay of the defining sums.
It is conditional on identifying the source inputs below and on
the stated arithmetic model. No Lean certificate is claimed.

## Result

Use **F = 1176.213** before the 0.123 fee if booking thousandths.
The direct installed price itself gives a better test than
adding Δ to the loose warm ceilings. Directed rounding, with
all rows shown rounded upward to millionths, gives

| Loads | P(Z) | Δ | P(X) |
|---|---:|---:|---:|
| 3–8 | 0.340005 | 0.045769 | 0.385774 |
| 9–11 | 8.217463 | 1.280003 | 9.497465 |
| 12–19 | 362.744108 | 61.774904 | 424.519011 |
| 20–28 | 546.881397 | 91.214549 | 638.095945 |
| 9–28 | 917.842967 | 154.269454 | 1072.112421 |
| 3–28 | 918.182972 | 154.315223 | 1072.498194 |

Subtotals use the unrounded endpoints. In particular
**154.315222 < Δ < 154.315223**. The high installed price is below
the 1262.444420259 target in [RetainReplay](RetainReplay2752.md).
These are the defining offset prices. No warm witness inequality
is used to evaluate them.

Assuming the natural terminal cap 103.713903664, apply
Library.offsetValid with sharedReady, Adjusted.retained
with naturalChecked, then Adjusted.combinedPrice. The first
three bands use the same X. Thus a sufficient pre-fee F is

    1072.498194 + 103.713903664 = 1176.212097664.

If only Δ is used with the warm allowance, take instead
958.914184783 + 154.315223 + 103.713903664 = 1216.943311447.
Both methods fit Fold F=1432. The earlier band allowances
1.391911553 and 91.521911553 both fall short of Δ. Even P(X)
itself exceeds both associated direct caps of 960.306096336
and 1050.436096336. This rejects those bookings with the stated
terminal cap and installed library. It does not prove a lower
bound on the physical retain cost.

### Revised packed band target

For [BandRebalance](BandRebalance2752.md) with J = 2278702757/2²⁰,
L = 1144 and F = 1394.359705924 the result fits either way.
Use the revised caps in hM1_of_balance. Here are the outward
endpoints to billionths from the two runs.

| Quantity | Lower | Upper |
|---|---:|---:|
| P(Z) | 918.182971292 | 918.182971296 |
| Δ | 154.315222070 | 154.315222072 |
| P(X) | 1072.498193362 | 1072.498193367 |
| F room using P(X) | 218.147608893 | 218.147608898 |
| 331.731617477 minus Δ | 177.416395405 | 177.416395407 |

The trial J and natural terminal inequalities are still required.
For strict OR one can retain the fixed Fold caps.

## Forward expansion

Use [accountRate and sweep](../../src/Uniform2754ChainRimOffsetAction.lean)
and [the rank books](../../src/Uniform2754ChainRimBooks.lean).
Multiply the binomial root mass at positive lit count by the
width and load weight, including 10⁶, from SixInputs.weight.
At step zero no entrant term survives since starts u 0 = 4.
Use the two root charges at each output j with flags 0,1.
For steps 1 through 6 use the empty mask. In a state write

    (k,i,g,c; f,m,h)

for lit, ages one, two, three and the three marks. With
F=q−k−i−g−c and R=current u step, the generating polynomial
for activations from the oldest two groups is

    (1+4z)^h (1+2z)^(c−h) (1+Rz)^F.

This expands dualScan and scan. Choose r marked and p ordinary
age-two activations with weight choose(m,r) choose(g−m,p)
4^r 2^p. Here m ≤ 1. For degree e of the displayed polynomial,
let t=r+p, n=e+t. Keep n<26. Multiply by the lane charge at
(k+n,n,t,j,flag), then add to

    (j,k+n−j,i,g−t; flag,f,m−r).

This is exactly Marked.step. A true flag at j=k+n has zero
charge. The first step after the root uses the width-specific
book. From step 2 the books coincide. R is u/(u−1) for steps
1 and 2, then (2u−1)/(2u−2), then (32u−31)/(32u−32),
then one. Merge widths after step 6.

## The two offset scans

Let K be the lit count plus activations at step 7, j its output
and b the total activations at 8. Write v for the last mask,
M for the nonempty mask at 7, d for its least set bit and
c for the last output. Keep both activation counts below 26.
The true and false charges at step 7 can be added because the
new mark is age one at step 8 and does not enter the cell.

For step 7 choose the same t,r as above, x marked and y
ordinary age-three activations, and e ordinary older activations.
Then n=t+x+y+e and K=k+n. Multiply the age-two weight by

    choose(h,x) choose(c₀−h,y) 4^x 2^y choose(F,e),

where c₀ denotes the input age-three count. Put N=q−K−i.
There are U=g−t new age-three positions with m−r marks.
Store V=c₀−x−y and H=h−x if d≤1 and zero for both otherwise.
These are the surviving **previous** age-three counts used by
oldBound. All N−U older positions now activate at unit rate,
including the V positions. They cannot be treated as still
having their previous activation weights.

Choose w marked and z ordinary activations from U and a more
from the N−U older positions. Write b₀=w+z+a. Multiply by

    choose(m−r,w) choose(U−m+r,z) 4^w 2^z choose(N−U,a).

For this choice set Y=min(N−b₀,U−w−z+V) and
J=min(Y,m−r−w+H). These are exactly the two minima of
[terminal](../../src/Uniform2754ChainRimOffsetTerminal.lean).
For p₀ picks by the final assignment among these older positions
use the coefficient of degree p₀ in

    (1+4z)^J (1+2z)^(Y−J) (1+z)^(N−b₀−Y).

This is the function older in the evaluator. Accumulate by
(K,n,t,i,b₀,p₀,f) before multiplying by the step-seven mask
charge. The groups d≤1 and d≥2 are evaluated separately.

The i positions of age one at the input to 7 are of age two
at 8. Let l survive both step 8 and the final assignment.
Take degree i−l in (1+4z)^f (1+2z)^(i−f). Choose t₈ of these
i−l for step 8, leaving the rest to the assignment. Both
events have the same weights 4 and 2 with the common assignment
denominator handled later. The binomial choice is exact for
each selected subset regardless of whether its mark was selected.
Now b=b₀+t₈ and p=p₀+i−l−t₈. Multiply by the final lane at
(j+b,b,t₈,c,v). This proves the grouping used in stage8.

## Menu and difference

Use the [shared rows](../../src/Uniform2754ChainRimWarmMasks.lean)
at count K. For isolated rear masks 4 and 8 use j+b through 5
and min(11,q,blockLimit(j+b)) otherwise. Use zero on every
other mask. At q≥13 pool front rows in the high region by
mask cardinality and rear rows in the high region or at s≥4
by lastKey. In the isolated case the possible indices for
q≥13 are 0,…,5,10,11. The unused 6,…,9 have distinct first
components in lastKey, so cannot affect the maxima.

Divide ticket coefficients by factor at their own degree and
marked count. This gives a factor 1/1024 per push and another
1/2048 on its two marked coefficients after including precision.
For a draw use ceil(2³² min(r,v)/r)/2³² at residual r and
height v. For a repeated action with multiplicity m use
ceil(2^(32m)/m!)/2^(32m). In Cook.visit the latter coefficients
are added in descending order by Horner evaluation. Rear starts
use pad 12 only on the first push of an empty suffix. All other
pads follow [MenuRows](scripts/Uniform2754WorkerThreeMenuRows.py).
The near and far first slots are added, with the extra anchor
push on the far one. Products truncate above q because degree
never decreases in the ticket recurrences.

For fixed s,p,y let d₀ be the front degree minus overlap r
and e=s+p−d₀. Form the sum over d₀=0,…,p, r=0,…,p−d₀,
t=0,…,d₀ and u=0,…,e with t+u=y of

    front(d₀+r,t+r) choose(t+r,r) (p−d₀)↓r rear(e,s,u).

Select high exactly when d₀+r or e exceeds 12. This is
[leftFeature times rightFeature](../../src/Uniform2754ChainRimFeature.lean)
at the masked degree p and index y. A raw product with index
above q cannot carry into the range of interest. Indeed the
index is at most raw degree plus s, so a carry forces degree
above q−s, whereas p≤q−K−b and s≤K−j. Multiply by
p! (K−j)↓s / 2048^p from kernelCost, with ↓ denoting the
falling factorial. The powers of 2048 here account for the
assignment picks in the preceding section.

Put L=q−K−b−p. At index y, starting from price(c,·), first
apply L−l low and j+b−c hot operators. Then apply K−j−s+l
medium operators for Z or hot operators for X. These counts
follow by substituting the hits i−l−t₈ into [terminal](../../src/Uniform2754ChainRimOffsetTerminal.lean)
and [kernel](../../src/Uniform2754ChainRimWarmKernel.lean).
All are nonnegative. The final argument needed is at most
y+q−p−s−c ≤ q−c. At c≥6 use the invariant pulse and sum
the last charges into one bucket.

Write E for forward shift. Accumulate warm value w and
difference δ together. Initially δ=0 after all common operators.
Each remaining operator sends

    w ↦ w + 4 Ew / 2048
    δ ↦ δ + (8 Eδ + 4 Ew) / 2048.

Adding the updates gives exactly the hot update on w+δ. This
computes the positive kernel difference without cancellation.
There is no problem distributing it over the scans. All menu
coefficients, charges and assignment weights are nonnegative,
so the maximum with zero in close fixes each word. The only
other maxima in the menu calculation are common to both prices.

## Input identification and rounding

The inputs use [SixRank](scripts/Uniform2754WorkerThreeSixRank.py)
and [MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py) on the
project word frequencies. In [RetainLanes](scripts/RetainLanes2752.py)
evaluate the center, unrestricted and late linear factors with
exponents K−n,n−t,t. The multinomial in unitScale cancels the
one in the packed power. Summing over masks with alternating
signs on supersets is signedAt. For radix R the remaining
denominator is R (16 R)^K 4096^n. Use the phase-zero value
and half the phase-two excess separately, applying positive
part and ceiling at 2^500 to each, as in
[splitPrice](../../src/Uniform2754ChainRimBook.lean).
Final cost uses the single last book. The packed positive
sums use 19·28+16 bits per digit since each linear coefficient
sum is below 2^19 and a bucket has total frequency below 2^16.
Differences are taken only on unpacked integers. Root charges
agree after binary64 conversion with the 56 nonempty-load
rows of TraceLight. This route uses the rank functions before
the additional 25-bit clipping of the warm streams.

Use [MenuGuide](scripts/Uniform2754WorkerThreeMenuGuide.py) for
the selection bytes and gap limits. The fee fields use radius
two. The signed [moments](Uniform2754WorkerThreeMoments.md)
are evaluated through degree 28 with their positive-part digest
checked. As in the previous paper calculations the installed
program, rank catalogue interpretation, weights and candidate78
entries must match these mathematical inputs. No comparison of
all generated Lean objects is asserted.

The replay uses IEC 60559 binary64 with gradual underflow,
rounding toward minus or plus infinity throughout the respective
runs, without reassociation. Every nonintegral exported input
is a correctly rounded integer quotient or rational in Python.
Each positive input is widened by a binary64 neighbor in the
direction of the run. Decimal transport uses round-trip strings.
Assume correctly rounded parsing in the selected direction or
to nearest. All nonzero input values are normal. The other
input fields are small exact integers. From these intervals
the C++ computation uses only nonnegative sums, products,
maxima and quotients with exact positive denominators. This
includes u^q, an exact power of two. All discrete choices are
integer computations except for omitting zero contributions,
which preserves both endpoints. The integer draw numerator
fits in 64 bits. The checks on binary64 and the rounding mode
in main should be kept enabled. Hexadecimal endpoint strings
are summed as exact rationals by [RetainSum](scripts/RetainSum2752.py).
This is an interval calculation under the stated arithmetic
assumptions, not formal verification of a compiler or hardware.

## Reproduction

Run from the repository root with an empty local directory B,
CPython with NumPy, and Clang supporting strict floating point.
Use the same machine for the native binary64 lane arrays and
their consumer. For example, in zsh

    S=docs/reduction/scripts
    python3 -I -B "$S/RetainInputs2752.py" moments > "$B/moments.json"
    python3 -I -B "$S/RetainInputs2752.py" table "$B/moments.json" > "$B/table"
    python3 -I -B "$S/RetainInputs2752.py" {3..28} > "$B/menus"
    python3 -I -B "$S/RetainLanes2752.py" 28 "$B"
    c++ -std=c++17 -O3 -ffp-model=strict -ffp-contract=off "$S/RetainDelta2752.cpp" -o "$B/run"
    "$B/run" "$B" 3 28 lower > "$B/lo"
    "$B/run" "$B" 3 28 upper > "$B/hi"
    python3 -I -B "$S/RetainDirect2752.py" "$B" > "$B/small"
    python3 -I -B "$S/RetainSum2752.py" "$B/lo" "$B/hi" "$B/small" 1394.359705924

[RetainDirect](scripts/RetainDirect2752.py) independently traverses
the marked scans at q=3,4,5 using the same charge arrays, exact
integer menus and separate sleeper products. It compares to
relative tolerance 10^−11. The scratch lane arrays alone
occupy about 293 MiB, outside the submission. A kernel version
would need to regenerate or stream its values. No competition
resource gate is inferred from the paper calculation.
