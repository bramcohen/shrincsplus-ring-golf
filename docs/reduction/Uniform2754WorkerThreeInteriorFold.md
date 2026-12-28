# Grouping large center counts in the interior calculation

**Conditional paper bound, unrefereed.** For widths 16, 32, 64 and loads 4 through 28
the [grouped calculation](scripts/Uniform2754WorkerThreeInteriorFold.py)
gives

    totalCost exactRows ≤ 2,239,184,196 / 1048576 µG < 2,135.452458 µG.

It uses the labelled tickets and the coverage and matching argument of
[Interior §§1–5](Uniform2754WorkerThreeInterior.md#1-the-amount-to-be-bounded). The calculation replaces the
ordinary site inequalities and the summation over blocks. It retains
the first-marker sieve, the rank alphabet and the guard law. The
original bound of 2,033.777886 µG is tighter.

By [`splitTotal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/97e3c4fe19464eb1057ec1f7b86961e46bd10dd6/src/Uniform2754ChainPhysicalInvoiceSplit.lean#L33-L38)
the left side equals the sum of the actual triple, other and gap costs.
[`Prices.low`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/97e3c4fe19464eb1057ec1f7b86961e46bd10dd6/src/Uniform2754ChainPhysicalInvoiceBudget.lean#L35-L42)
can use the joint bound with `exactValid` if its three allowances
sum to at least that much. Separate allowances would need separate
proofs. The estimates below have no bearing on the other load ranges.

## 1. Fewer terms for ordinary sites

Use the positive polynomials of [First §5](Uniform2754WorkerThreeEarlyFirst.md#5-a-smaller-charge-for-later-roots)
and its [selected-site inequalities](Uniform2754WorkerThreeEarlyFirst.md#7-the-forward-prices).
Write Y for the eight positive integer X prices in units of 1/32
before dividing by B = 2048. The class indices are 0,…,7 for weights
1,…,128. As in Interior §5 raise each of the ten inputs, including
the D and O prices, to at least 32. Write N = 32B and W = 2^80.
The [original expansion](scripts/Uniform2754WorkerThreeEarlyPrices.py)
uses denominator W N^4, inserting powers of N for degree below four.

**No sites prescribed.** In each monomial keep every factor of class
6 or 7. For the remaining d factors use

    ∏ Y_i ≤ (Σ Y_i^d) / d       when 1 ≤ d ≤ 4.

This is the arithmetic-geometric mean inequality applied to the
d powers, counting repetitions. Leave an empty product unchanged.
The denominator d divides 12. Sum with a common denominator of 12,
round up once and add the two direct terms. Call this numerator H.
The ordinary price is H/(W N^4) rounded up to the 2^−88 grid.

**Prescribed sites.** A line of the expansion for a fixed choice J of
r sites has numerator V_J. It contains each prescribed factor Y_i.
Let S = (1,2,4,8,17,42,76,250) and D be the least common multiple of
its entries. For each monomial remove exactly the factors in J and
multiply the coefficient by ∏_(i in J) (D/S_i). Increase each remaining
factor to the largest Y in its group, using groups

    {0,1,2,3}, {4,5}, {6}, {7}.

Let M_r be the largest resulting line value for r prescribed sites.
All coefficients are nonnegative, so discarding a line covered
coefficient by coefficient by another of that order preserves the
maximum. In particular

    V_J ≤ M_r ∏_(i in J) (Y_i S_i / D).

Choose f on the 2^−20 grid, rounding upward until
M_r ≤ H (Df / 2^25)^r for each r = 1,…,4. The code uses integer
upper roots. Thus the outgoing factors α_i = ⌈Y_i S_i f⌉ / 2^25
give V_J ≤ H ∏_(i in J) α_i for every choice at once.
For D and O divide the corresponding direct numerator by H and
round up on the same α grid. They are singleton alternatives.
Apply the one-factor deduction in Interior §5 to these inequalities
and retain the componentwise maximum over incoming flags there.

For each order `pack` puts one line per field in an integer. It sets
the field width to the bit length of the largest line evaluated at
all inputs N. Every actual input lies below N. Positivity bounds
each partial sum by this same value. Thus the fields of the packed
dot product can be read separately without carry. Across all 204
forms this leaves 77–93 terms for H and 46–49 packed monomials for
the four maxima. The ungrouped expansion has 398–429 terms for H
and 3,464–3,833 individual entries for the prescribed lines.

## 2. Two sums for an exit interval

For load q use the increasing limits 1, 2, 3, 6, 12 below q followed
by q. A label has at most one run in a four-turn block. Hence there
are at most q exits, even including the compulsory arrival's run.
Use the same extra two exits in block zero at width 16 and the same
unrestricted last two blocks as in [Interior §2](Uniform2754WorkerThreeInterior.md#2-positive-schedules).
Fix the first date, branch and current limit e. Compute all site and
first-marker prices using e throughout.

Keep a pair (V,E) for the suffix at each state. V includes all paths
permitted by e. E includes those exceeding the previous limit in at
least one block of the suffix. At the guard initialize (V,0) with the
rounded guard price. For an allowed transition of weight w with next
pair (v,a), add

    (w v, w v)    if this block exceeds its previous limit,
    (w v, w a)    otherwise.

For e = 1 mark every transition as exceeding. For larger e use the
previous block limit including the width adjustment. In the last two
blocks both limits are unrestricted. Induction on the suffix proves
this rule for the exact path sums. Every operation is monotone, so
upper bounds and upward rounding preserve both conclusions. At the
start use E only. Each actual schedule enters at its first covering
limit. There is no subtraction of approximated continuations.

## 3. Five states for the center count from date eight

Keep the initial counts 0,…,28. At date four use cutoff K = 7 and
at each boundary from date eight through the guard use K = 4. For a
true count c write

    i(c) = min(c,K),      s(c) = 16^max(c−K,0).

Use K = 29 for the initial counts.

For both components store an upper bound at i(c) that dominates the
true continuation divided by s(c). The guard takes the maximum of
these quotients, rounded up. For a transition from c to h, use the
scale s_next(h)/s(c). Sum over the possible h for each destination
index. For the grouped input index one may also sum over all c ≥ K.
That sum dominates the contribution for each particular c by
nonnegativity. This proves the invariant by induction. It does not
assume a geometric decay in the probability of c.

A first-marker coefficient depends on c. Use the maximum of each
coefficient separately over the counts in its input index before
combining the ordinary, free and forced continuations. This is safe
even when the sieve changes its chosen order with c. Unavailable
forced days have zero weight. The ordinary and modified continuations
otherwise follow [Interior §6](Uniform2754WorkerThreeInterior.md#6-summing-blocks-without-fixing-names), component by component.

## 4. A polynomial for the discarded rank tests

At a block let m count extra arrivals and let b be one if a
compulsory arrival is present, zero otherwise. Retain the original
limits on c and h and m+b ≤ 14. Use the full mask calculation if
c is below cutoff and m < 5. Treat every initial count as below
cutoff in block zero. For all other terms use the following upper
bound.

Let x count exits and z count survivors. Let I be the supported
local arrival days in {0,1,2,3}. Define

    L = (15x + z)/16,
    A_d = (1−2^(d−3)) x + 2^(d−3) z,
    A = Σ_(d in I) A_d.

An entering run survives with probability 1/16. An arrival on day d
has 3−d remaining turns, giving A_d. With a compulsory arrival on
day r use F = A_r, otherwise F = 1. Its incoming site and bit have
already been paid. Let p be the largest extra-arrival numerator
on a supported day, in units over B, or zero when I is empty.
Set p′ = max(0,p−i(c)). The rank-free charge is

    [x^(c+m+b−h) z^h] L^c F A^m · (p′/(2B))^m / m!.

Indeed each extra site after deductions has numerator at most p′.
Replacing the dated price by p′ permits summing all ordered days
with one reciprocal factorial. The factor 2 per arrival pays its
bit. Once the rank restrictions are dropped only independent run
lengths remain, since the runs use distinct labels within the block.

Multiply by the product over the four slots of the larger of one
and the undeducted ordinary slot charge, using one at the first
slot. This covers every actual mask, including a free slot.
For each continuation component take the larger value over the
two possible next flags, keeping the deterministic flag when no
new bit can be set. This bounds the weighted mask average with no
factor for the number of masks. The exit count c+m+b−h is still
known, so §2 applies unchanged. Use this estimate on the exact
probability before any rounding of the old mask fields.

The coefficient of each power of p′ can be summed once for fixed
book, day support, compulsory day and exit limits. In particular
the polynomial depends on neither the first date nor the rank fees
when those parameters are held fixed. The driver uses 1/32 units
for p, giving a denominator of

    16^(c+m+b) · 16^max(c−K,0) · (2B·32)^m · m!

after scaling as in §3. Every nonempty grouped term has c ≤ 18
since the initial block supports no arrivals. At date four the
excess c−K is at most 11, and later it is at most eight. The exponent
of two before m! is at most 4(18+14+11)+17·14 = 410. Thus
14! · 2^416 is a common multiple, also
divisible by the mask scale of Interior §6. The code checks the
divisions. The four slot factors add their common denominator
(2^88)^4.

## 5. The remaining masks

For c below cutoff and m < 5 keep the dated extra arrival and
all sixteen masks of Interior §6. To compute their law, fix the
target rank word and a set of slots on which a win is forbidden.
For each kind of run the [word profile](scripts/Uniform2754WorkerThreeEarlyWords.py)
gives the two coefficients for exit and survival with this test.
Multiply the linear polynomials for the entering runs and the
forced run if present. For each undated extra use the sum over its
supported days. Average the products over one common target word.
For a fixed day distinguished among the extras, use the forced
polynomial for its run and the m−1 power for the rest. The
symmetry factor remains 1/(2Bm) times its site numerator, as in
Interior §6.

For a radix n book with k retained individual input counts and
a possible forced run, let a be four if extra arrivals are
supported and zero otherwise. The largest unnormalized field is
bounded by

    n · (16n)^(k−1+a+b) · 4^a.

There are n target words, at most 16n outcomes per run and at
most four day choices per undated extra. Packing by survivor
count with this bound permits multiplication and truncation
above the retained h. Higher degrees can never contribute to a
lower one. The Boolean inversion from forbidden wins to exact
masks subtracts subsets of the events left after the earlier
bits, so every field remains nonnegative and there is no borrow.
Round the resulting exact-mask probabilities up on the 2^−320
grid as in Interior §6. In the subsequent packed sums the driver
checks that the sum of all fields fits one field.

For a middle block with all four days supported, count the triples
(c,m,h) before the exit test, once without a forced day and once
with a specified forced day. The full masks would use 4,251 such
triples. Here the exact part uses 200. These counts sum
1 + min(12,c+m+b) over 0 ≤ c ≤ 12, 0 ≤ m ≤ 14−b and b = 0,1,
then over 0 ≤ c < 4 and 0 ≤ m < 5. The remaining terms use §4.

Apply §2 to both parts of the block. Round each component up to
the 2^−200 grid at the guard and each block boundary. Use the
original binomial weights for the initial counts at flag zero.
Add the spill of Interior §2 once for each width and load. Multiply
by the original weight from Interior §1 and take one ceiling per
pair. This proves the claimed bound subject to the paper inputs
and the arithmetic below.

## 6. Replay and scope

Run with Python 3.11 or later and assertions enabled from
`docs/reduction`. The [checks](scripts/Uniform2754WorkerThreeInteriorFoldCheck.py)
use the original expansion and word law. The complete calculation
covers 21,114 combinations of width, load, first date, branch
and exit limit.

```sh
python3 -IB scripts/Uniform2754WorkerThreeInteriorFoldCheck.py
python3 -IB scripts/Uniform2754WorkerThreeInteriorFold.py --width 16 --load 21 --trace
python3 -IB scripts/Uniform2754WorkerThreeInteriorFold.py
```

The checks verify 442,230 price inequalities at five input vectors
per form, compare 56,640 mask fields and reproduce 139,177 grouped
coefficients by binomial expansion. They also compare ten grouped
values against the [original forward sum](scripts/Uniform2754WorkerThreeInteriorCheck.py)
with the new site prices, using high and preceding limits at the
same prices. Nine forward differences are positive. All ten lie
below or at the grouped value. This comparison checks the examples
only. Section 4 bounds the unrounded probability directly. It
requires no ordering between two different upper bounds.

| Width | Loads | Ticks including spill |
|---|---|---:|
| 16 | 4–28 | 1,725,728,490 |
| 32 | 4–28 | 508,992,981 |
| 64 | 4–28 | 4,462,725 |
| All | 75 pairs | 2,239,184,196 |

The sample gives 188,191,991 ticks. The aggregate digest is
`e9f8708218d044dba57b065a4263a195980161bcdf5e917e38d292432d6d5b23`. The digest convention is that of
[Interior §7](Uniform2754WorkerThreeInterior.md#7-replay) with x the second component
summed over the weighted initial counts. To divide the run,
use its four lists of loads with the new driver. Combine disjoint
logs with `--combine`, which reads the `Fold` lines and rejects
missing or duplicate pairs. The combiner trusts those lines.

A four-way Python 3.15.3 replay with the listed load split and
`--trace` used 1,827.31 CPU seconds in total (user plus system).
The longest batch took 531.09 seconds and the largest per-process
peak resident set was 573,374,464 bytes. These measurements describe
one run of the arithmetic only.

The calculation still uses the original first-marker sieve, the
transport maxima and the rank profiles. This paper bound does
not establish a Lean kernel time, memory or source-size bound.
