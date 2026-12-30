# J3 matrix validation and packed evaluation

Paper design on main 86b0d7f6d, with the wiring of
`Uniform2752InteriorBandInputs` at 42d0f1a2ae. Run
`python3 -B docs/reduction/scripts/J3Packed2752.py` from the repository root.
This is an arithmetic check and a work count. No Lean timing is claimed.

**Recommendation.** Certify 20 complete tables once, by 544 independent
slices. Reuse the same 431-bit law fields in a wider accumulator. Pack
the exit counts together before multiplying by the site weights. Use
a four-step evaluation of the charge polynomial instead of forming its
16 coefficients. Aggregate the tail *after* testing the caps but
*before* evaluating at the site maximum. This preserves the rounded
matrix and every failure test on the successful fast path. The size
objection to the word-law literals is resolved locally. Time for the
whole closure remains unproved.

## 1. Which calls need a successful certificate

[CoreCheck.K](../../src/Uniform2752InteriorBandCoreCheck.lean) has
arrivals 14, small 5 and field 431. The input to
[Core.masks](../../src/Uniform2752InteriorBandCore.lean) uses count 5
when the support is nonempty and 1 otherwise. In the rate construction
a zero basic site returns zero and a nonzero site costs at least q times
32. The support is therefore determined before choosing flags. The
script enumerates the basic sites of the 75 pairs. An implementation
can simply check the support of the actual four sites and the forced
day before lookup. Fail the checker on a miss. Use day 0 in Lean for
no force and i+1 for Python day i.

| Book | Supports | Tables | Full pairs in decimal bytes |
|---|---|---:|---:|
| 0 | 0 | 1 | 757,614 |
| 1 | 8, 12, 14 | 9 | 3,325,350 |
| 2 | 15 | 5 | 966,275 |
| 3 | 15 | 5 | 966,253 |

The [Fold](scripts/Uniform2754WorkerThreeInteriorFold.py) no-force
weight uses the no-day table only at index zero. Day terms for m>0
read index m−1. A forced run reads m directly. Keeping all forced
indices and only no-day index zero gives 2,834 cells, 4,847,912 bytes.
Part 270 at a0772743c6 narrows this further to 2,774 cells by omitting
index four on book 3 days 2 and 3. Use the full 3,540 pairs first.
`coreIn` sequences the Option computations for the entire tables.
Discarding unused values without checking the omitted failure branches
does not prove success.

## 2. Certify one slice at a time

Fix the original stride, width L, word encoding and profiles for the
**whole** table. In a bitset group let E be the packed entering word,
A the sum of supported packed day words and P the multiplicity times
the forced word (or just multiplicity). At (c,m) the exact term is

    if c+m = 0 then P else (P * E^c * A^m) % L.

This follows by induction on c in gridAll and m in gridRow using
((x % L) * y) % L = (x * y) % L. In particular the starting word
is unreduced. Sum these terms **after** each individual remainder.
Induct over vadd to obtain the group value at index c*count+m.
For empty groups the default is zero. For nonempty groups every
grid has k*count entries. No proof about the meaning of the words
or about the absence of carries inside the original grid is needed.

A slice certificate checks the 16 sums and runs the four original
pack stages with all comparisons before subtraction. For each
h through min(c+m+forced,after) it extracts the fields, checks their
sum against the extracted group-zero coefficient, applies the exact
original ceil divisions and checks the resulting pair against the
literal. These h checks share the raw sums. The script recomputes all
544 slices and verifies all 3,540 pairs, including the intermediate
pack comparisons. It visits 640,222 profile terms. A slice has at most
1,838 terms, versus a full table's grid of sums, and at most 19 h.

**Proof boundary.** Define a result for a single (c,m) using the formula
above and prove the mapM over c then m equals masks by congruence
using the indexed grid lemma. For each slice prove its equality to
some literal list separately. Reassemble with the mapM cons and nil
lemmas, so the final proof uses the slice equalities without reducing
the grids. Use a distinct theorem declaration for each kernel check.
Many declarations can share a file. If the largest slice exceeds the
memory ceiling, cut at each of the 16 group sums. The largest group
has 323 profiles. Certify each group sum as a Nat equality, then check
pack and all h against those 16 literal inputs. If necessary subdivide
a long group by additivity. None of these steps needs a digest oracle.

Using hexadecimal tokens with four bytes of overhead per number gives
4,755,306 bytes for the packed words and 251,353 for the sums. The
optional raw subtotals take 2,031,256 more. This totals 5,006,659
or 7,037,915 bytes before proof syntax and enclosing lists. The latter
leaves 26,516,517 bytes of 32 MiB for everything else. Split by book,
well below the 8 MiB file cap. Do not persist the widened arrays,
the computed matrices, or the Python output in the certificate.
The smaller variant can recover each sum from the 16 fields after
checking the packing bound and can project away unused m **after**
proving successful slice evaluation.

## 3. Matrix contraction

Use base B = 2^896. Validate the four sites below 2^16 and each
nonnegative fee below 2^112. For a law indexed by (book,support,
day,c,j), expand the original fields once to

    R = sum over h,i of z[h,i] B^(16h+i).

Check each z is below 2^431 during slice validation. Cache R per
shard with an equality theorem. Multiply once per Core.weights term
and add within m. For each c the following single bound dominates
all h, both tags, and the unfiltered sum over m

    sum over m and weights w of w * max_h (sum_i z[h,i]).

It suffices to check it once with every supported site replaced by
65535. For fixed support the forced weights are monotone products
of truncated differences. For unforced m>0 the filter is equivalent
to a zero coefficient when site ≤ 32c, and the other factors are
monotone in the maximum. The no-arrival coefficient is constant.
The script's worst bit lengths are 421, 422, 422, 423, 423, 423 in
table order by support. This proves the original core carry test,
and ensures the wider sum has no carries either.

For t=c+m+forced, zero the low max(0,t−hi) exit groups by shifting
right then left by 16*896 times that number. Higher h than t were
already zero by the table shape. Add into All. If lo is positive,
repeat with min(hi,lo) into Old. Otherwise Old is zero. Extract
Old and All−Old for tags 0 and 1. Subtraction has no borrows since
the retained exit sets are nested. The flattened array need never
be converted to a list of CoreRow values.

For one nonzero h group evaluate its 16 digits by eliminating bits
3,2,1,0. Split at B^(2^i) into low a and high b. At the required
bit keep only b times COST. Else use

    a * COST + b * (if freed bit i then COST else charge i).

COST = 2^88. Induct on the eliminated bits to recover exactly
Matrix.products and clearBit followed by dot. A free bit must be
distinct from the required bit, which follows from the strict local
date condition. Every intermediate digit is bounded by the initial
digit sum times the product of the processed maximum charges, below
2^(431+4*112) < B. The quiet term is the original required-index
digit times 2^352, including index zero when no bit is required.
The last two blocks keep the total in the first slot. Else split
quiet and total minus quiet. Apply the unchanged ratio, scale and
exit clipping **outside** this packing. Add directly into the
six fields by clipped (c,h). An absent zero entry contributes zero
to advRow, whose accumulator is additive for fixed children.

## 4. Tail contraction

For each book, support and force compute the coefficient vector
of the step product by c and m once. The entering factor is
15+X, the forced factor has coefficient sum 16, and the arrival
factor has coefficient sum at most 64. Multiply the vector by
the original tail scale, checking divisibility at the same indices
as tailExact. Keep h from 0 through after. Pack one digit per h.
For each (hi,lo) cut the low digits using the original **unclipped**
c+m+forced, exactly as in §3. Put All and Old in adjacent groups
of after+1 digits.

Now add equal m coefficients by **clipped** entering index C=min(c,k).
This order matters. Matrix.tailParts evaluates the polynomial at
p = max(0,max(sites)−32C), including all c≥k in the last row.
For C<k the powers start at 5. For C=k they start at 0.
Use Horner in descending order and multiply by the lowest power at
the end. Every power in the interval is represented, even for a
zero coefficient. Book 0 has no tail since support is empty and
the original c ranges only through 28.

The sum of an unscaled coefficient vector is at most
16^(c+forced) 64^m. The scale is at most MASS / 16^(c+m+forced).
Even dropping the additional divisors gives a bound below
2^(453+28+224) per term after multiplication by p^m.
There are at most 29*15 terms in one digit, so 896 bits also
suffice for every Horner partial sum. Unpack before multiplying
by the cap and exit ratio. Clip h and add by tag as in coreParts.
These rearrangements preserve the matrix action exactly, including
when lo=hi or p=0. They need no modification of the transition,
first-date mixture, guard, final ceiling or previous-cap subtraction.

## 5. Work and decision gates

The script compares all six fields of every entry after sorting by
exit for 408 test matrices, spanning the supports, rel from −1 to 4,
plain, free and forced cases and three cap pairs. It counts the frozen
9,704 bands independently of the numerical rate computation. These are
structural counts, not an end-to-end replay.

| Work | Across 9,704 | Mean per band |
|---|---:|---:|
| Plain flag operators | 650,168 | 67 |
| Operators including local variants | 1,183,615 | 121.97 |
| Core inputs after sharing by f/2 and reusing plain for free | 482,011 | 49.67 |
| Weighted packed law terms before dropping zero weights | 25,958,419 | 2,675.02 |
| Upper bound on charge splits before zero skips | 56,522,588 | 5,824.67 |
| Tail power positions before grouping | 81,815,347 | 8,431.10 |
| Grouped two-channel Horner positions | 25,666,689 | 2,644.96 |

For the split bound the two tags are possible only with prev>0
and block<9. Later blocks have hi=lo=33 if prev>0. The largest
unexpanded law row here has 19*16*896 bits. The principal loops
per band therefore need about 2,675 big-integer scalar multiplies
for the core, at most 23,299 split stages on progressively smaller
inputs, and 2,645 packed Horner steps. Also budget for fee computation,
masks, indexing, tail coefficient preparation, advance and final mixing.
Use cache keys including book, support, force, hi, lo for the packed
tail coefficients. Keep fees and free-bit choices out of the shared
core key. They enter only at the split.

**Timing gate.** For average validation cost v seconds per slice,
average rates r and matrix plus propagation time t seconds per band,
and remaining work X seconds, the serial test is

    544 v + 9704 (r+t) + X ≤ 36000.

The measured single ratesL sample at 3.71 s extrapolates to 36,001.84 s
alone. This rules out claiming a serial pass on that extrapolation.
With v=1 and t=1 the matrix and validation allowance is 10,248 s
(2.85 thread-hours). Rates plus everything else must then average
at most 2.654 s per band on one thread. With 20 thread-hours as in
[CHECKLIST §4.2](../CHECKLIST.md), the same scenario and r=3.71 leave
25,750.16 thread-seconds for everything else. That arithmetic assumes
perfect use of two threads for a ten-hour wall target. The actual
critical path, import overhead and simultaneous memory matter. These
are break-even scenarios, not measurements of v or t.

First benchmark the maximum-profile slice (book 2, support 15,
forced day 0, c=3,m=4) and maximum-exit slice (book 0,c=28,m=0).
Then force the 20 lookup proofs and the matrix action using literal
rates for one complete band. Measure with rates inlined separately.
If either slice fails, cut at group sums before changing the law.
If the matrix is too slow, record time by tail assembly, charge splits
and propagation on one band before committing to all 138 shards.
The original 24 GiB memory and 32 MiB source limits apply to the
combined submission. This calculation does not establish that the
rest of that submission fits.

## 6. Frozen rates and whole-band checks

Run the script with `--sample` for 10 bands over four date/branch
groups, or `--pair 0 21` for the full 241 bands of the largest pair.
The former matched 1,052 operator calls and the latter matched 29,642.
For each call the script compares every matrix row after sorting by exit.
It also compares the final Fold.value after replacing every operator
by the packed implementation. The first (0,21) band has e=4, prev=0,
j=1 on the ordinary branch and 79 operator calls. Its final integer is
194657940910629411223581811575628090852935757500.
These are Python tests with the exact tariff and selection construction.

**Cost sensitivity.** The first band calls 34 ordinary slots at eight
flags. The rowFlags repetitions reduce those 272 calls to 218 distinct
(slot, flag class) pairs before any price collisions. The frozen schedule
has 1,589,312 ordinary calls, 1,522,921 after this reduction. Scaling
3.71 seconds by 1,522,921/218 gives 7.20 thread-hours. A fixed component
per band would push that linear model toward 10.00 thread-hours.
Coverage layout and cache behavior vary, so neither endpoint is a bound.
The sample in InteriorSlotCost2752 at 42d0f1a2ae had 11,348 distinct
price inputs in 13,264 calls. A global exact-price dictionary alone
looks unlikely to remove the bulk of this cost.

For planning use the following explicit sensitivity model for matrix
work. Allow 8 primitive arithmetic operations per weighted term including
the factorial weight recurrence, 6 per split stage (two digit slices,
shift, scalar multiply, add and an index), 2 per paired Horner position.
That gives about 166,500 primitives per band before fees, cap cuts,
assembly and propagation. Allow another equal amount for those operations
as a scenario. At the 2 and 4 microsecond assumptions of InteriorSlotCost2752
this is 0.67 to 1.33 seconds per band, or 1.8 to 3.6 thread-hours.
With one second per validation slice the combined rates, matrix and
validation model is **9.15 to 13.75 thread-hours**. Elaboration, imports
and the rest of J3 still have to fit. This is already too expensive for
a small fraction of a 20 thread-hour closure. The primitive timings
come from a planning assumption, and wide multiplication, proof overhead
or repeated reductions could make this substantially slower. Benchmark
one declaration before multiplying this design across the plan.

For example, a two thread-hour allocation with 544 seconds reserved for
table checks would allow only 0.686 seconds per band for everything else.
Even the low combined scenario above would require about a fivefold
reduction. The 24 GiB cap limits the memory of concurrent checks together.
