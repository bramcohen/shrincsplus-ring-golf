# Checking the four retained H1 comparisons at 2,752 bytes

**Insert exit 4 in Sweep.** Keep every original price cap and every
spill term. At all 78 live pairs the revised bound on the retained
probability is less than 999/1000 of the original `sweepBound`. This
also holds with upward rounding alone in the smaller calculation
of §3. The other three comparisons pass with their existing endpoints.

I checked [Retained H1](RetainedH12752.md) against the
[four arguments of heavy_of_retained](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src/Uniform2752LargeRetained.lean#L20-L34)
at `b25a597423`. The table gives the least difference between the
integer cap and the tick quote just before the final ceiling.
Each difference is rounded down to twelve decimal places. For First and Middle the quote is
the positive forward calculation of §4.

| Comparison | Rows | Closest (u,q,j) | Room in ticks |
|---|---:|---|---:|
| Original Sweep | 78 | 16,48 | 0.020396959509 |
| Sweep with 4 | 78 | 64,71 | 0.172063280366 |
| First | 51 | 16,41 | 0.031130796909 |
| Middle | 51 | 16,36 | 0.032894314572 |
| Final | 408 | 16,34,43 | 0.040702565263 |

These are paper implications of the site, scheduling and history
bounds used in [LargePhysical](LargePhysical2752.md). I checked their
application to the retained events and recomputed the prices. The
[companion](scripts/Uniform2754WorkerThreeRetainedH12752.py) shares
the published price inputs. It does not sample ticket tuples or
formalize the physical bounds in Lean.

## 1. Restrict the witnesses first

Use q = i+1, u = 16·2^k and W = 2^20·10^6·weightW k q on the
unconditional product of q helper tickets and one target. The
strict upper cutoffs on q are 69, 73 and 74. The lower cutoff is
29 inclusive. The code checks the 129 weights by cancelling the
powers of two in `npos`, `Load.common` and `Load.unitCap`.

In [physical](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src/Uniform2752MarkedPhysical.lean#L17-L22),
the first two tests count equal sites at zero and four. The later
ones count equal sites at 8,12,…,44 and labels arriving in each
four-turn block. The additional resolution test is absent from both
retention predicates. Write T(a,b) for counts below a and b at
the first two tests, then at most 12 centers and at most 14 arrivals
per block at the respective tests. Write S(a,b) for the corresponding
explicit charge of [Retained H1 §1](RetainedH12752.md).

For fixed runs with c entering, m arriving and h surviving, there
are c+m−h exits. Indeed a label has one central interval within a
block. The four entering differences are disjoint, so summing the
four changes counts labels. A fourth-turn arrival adds to both m
and h. A compulsory arrival is included once. An immediate
non-arrival has its own cost and adds nothing to m.

Take the peak M over blocks 0 to 8, first deducting two from block
zero only at width 16, with a floor at zero. There are no arrivals
in this block. Later blocks have at most 15+14 runs for Sweep and
18+14 for First and Middle. Thus the endpoints ending at 29 or 33
cover T. Blocks 9 and 10 retain the permanent tests only.

For each endpoint e restrict the *actual* positive witness sum to
p < M ≤ e, where p is the preceding endpoint. Include M = 0 in
the first class. Run counts survive the relaxation of other
exclusions. At fixed e both cutoffs therefore select nested subsets
of the very same sum. An unrestricted upper bound with an estimated
omitted mass subtracted would give no such conclusion.

## 2. Where the small Sweep margins come from

On a regular draw in T(30,16), at every unresolved slot through
35 use the singletons and the positive power of short-marker weight
in [Sweep §§2–4](Uniform2754WorkerThreeEarlySweep.md). When no
singleton is present that weight meets the required length, so the
sum dominates one. Dropping a test costs one. The complete-cover
recursion handles the last eight slots. These covers multiply on
each draw even with reused labels. An ordered list of m arrivals
has weight 1/m!.

The ordering in Sweep Lemma 1 matters. Hold the target, runs,
masks and guard offsets fixed. A reused label's last prescription
can supply at most one outgoing excess. Eliminate a whole root
with its distinct outgoing sites before allowing the remaining
heads independent choices. Every ordinary edge goes to a later
root. Guard heads stay until the end. This gives a product of the
slot prices H and the prescribed contact prices. The guard may be
dropped at fixed survivor count, giving the minimum with one in
[LargePhysical §2](LargePhysical2752.md). Its offset multiplicities
are already in the column counts.

For the incoming prices the checker enumerates the residue
interval of every source site at each lag. For each destination
and target suffix it then forms the tuple of eight-coefficient
columns, one per lag. In each shorter lag use the corresponding
low bits of the same suffix. Preserve both guard orientations at
lag nine. At every depth the set of tuples agrees with the paths
of the compressed price graph. This checks 1,049,598 ordinary and
3,144,702 guard positions across the depths. Equality of the sets
suffices because the operation is a maximum.

For a fixed target column and subset S of the four
tests, let a(S) count central helper columns covering none of S
and b(S) the analogous sum over the six noncentral offsets. For
h survivors and d extra witnesses the full-cover count is

    Σ_S (−1)^|S| a(S)^h b(S)^d.

Sum this over target columns with their multiplicities. All 65
counts agree with the forward union recurrence. The denominator
is 1020^(1+h+d), since the offsets were summed and the target
was averaged only once.

Let F_e(t) be the resulting schedule sum at **price e**, with M ≤ t.
The part of the old sum priced at five is F₅(5)−F₅(3). Replace it by

    F₄(4) − F₄(3) + F₅(5) − F₅(4).

This changes the price only on M = 4. In that class the exit term
in an ordinary supported numerator is 4 at s ≥ 11 plus the same
width allowance through s = 14. The guard exit term is 12, since
the lag-nine and lag-ten exits both come from block 8. Recompute
all downstream choices, block maxima and terminal prices at four.
No monotonicity of the optimized prices in e is necessary. Each
class has its own physical comparison before any numerical saving
is taken.

| (u,q) | Cap | Old room | Room with 4 |
|---|---:|---:|---:|
| 16,48 | 128678 | 0.020396959509 | 4103.965914733082 |
| 32,47 | 960682 | 0.030838409013 | 51546.023223694419 |

Both columns of room include the same spill and are rounded down.
At these pairs the gap between the two directed evaluations of
the original schedule is below 10⁻²² tick. Its exact rational
contraction gives the same final ceiling on every row. The 0.02
is the distance to the next integer of the old quote. The large
saving comes from repricing exit four. The revised width totals
are 1,157,235, 3,791,670 and 46,384 ticks, or **4,995,289** against
5,284,316. The least room as a fraction of the existing integer
cap exceeds 1.4041% at (64,47).

## 3. A positive Sweep calculation with smaller integers

Use endpoints 1,2,3,4,5,8,13,20,29. For each adjacent p,e let Cᵢ
count block transitions staying at or below p and Dᵢ those above p
and at most e, both at price e. Classify the last two blocks at
exit zero. At the first endpoint put all admitted mass in one
matrix and start paid. At later endpoints start waiting. With
terminal column g and initial row v(c) = binom(q,c)(u−1)^(q−c)/u^q
for c ≤ 29, the charge for one bracket is

    (v,0) · ∏ᵢ [ Cᵢ   Dᵢ    ] · [ 0 ]
               [ 0    Cᵢ+Dᵢ ]   [ g ]

for a waiting start, and the same expression with (0,v) when
paid. Products run from block 0 through 10. The upper right block
chooses the first crossing once. A waiting path at the end pays
zero. This is the two-state form of
[SweepMatrix.walk](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src/Uniform2752LargeSweepWalk.lean#L16-L31).

For one book of size n put U = 16n. On a common target word,
for each requested subset of unresolved slots count the helper
words losing all required ranks up to the first divergence. A
divergence on a requested slot is forbidden. Write a+bz for the
resulting run numerator, with z recording survival. For ordinary
arrivals sum the numerators starting just after each supported
turn to obtain A+Bz. At fixed c,m,h take

    [z^h] (a+bz)^c (A+Bz)^m.

Sum over target words with multiplicity. For each subset subtract
the counts of its strict supersets, largest first, to recover exact
masks. All counts are nonnegative and sum to the empty-request
count. For a mask R multiply its count by

    (Pmax/(2·2048·U))^m · ∏_(t in R) H_t / (n U^c m!).

Here Pmax enlarges positive arrival prices within the block,
preserving zero support. Assign this term to its adjusted exit
class from c+m−h. No signed coefficient is rounded.

The checker evaluates the product forwards without step rounding.
It also encloses each bracket by contracting backwards in both
directions, rounding the terminal column and each matrix action.
For the upper difference round the admitted arm up and the nested
arm down. The comparison with the old denominator 2^176 u^q
uses the retained sum alone.

For a version requiring **only upper bounds**, round each H up on
the 2^−16 grid. Round C and D separately up on the 2^−36 grid
after summing exact entries. For the first endpoint round the one
admitted matrix once. Start with P = ⌈g⌉₉₆ and Z = 0, where ⌈·⌉ᵣ
rounds up to multiples of 2^−r. Working backwards take

    P′ = ⌈(C+D) P⌉₉₆,      Z′ = ⌈C Z + D P⌉₉₆.

Use the old P on both right sides. Each step dominates the exact
continuations by positivity. Sum vP for the first endpoint and
vZ for the rest. The scaled cell sums fit below 2^62. The products
with the continuations use arbitrary precision.

| Slot, cell and state rounding | Sum of ceilings including spill | Least fraction left in the original retained bound |
|---|---:|---:|
| 112, exact, directed 176 | 4,995,289 | 0.001490442699 |
| 16, exact, directed 96 | 4,997,712 | 0.001142456576 |
| 16, 36, upward 96 | 5,000,640 | 0.001073251135 |

All three minima occur at (64,72) and are rounded down. If N is
the original retained numerator and V is the new unnormalized
integer sum at shift 96, the last check is simply

    1000 · V · 2^80 < 999 · N.

For Lean, use [partition k true true E](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src/Uniform2752MarkedPartition.lean#L14-L24)
with E the regular event. Bound each retained summand by the
corresponding product, then compose with
[sweep_budget](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src/Uniform2752LargeSweepBudget.lean#L101-L128)
using nonnegativity of W. This adds S(30,16) once.
The earlier `capped_sweep` specializes to the eight endpoints and
already removes the restriction.

## 4. First and Middle

Use T(34,19) for both ranges. Before the first date j an unresolved
slot needs D or O. At j enforce missing resolution. As in
[FirstInterval §§2–3](DeepFirstInterval.md), take an inclusion-minimal
large list retaining the occupied union. Each entry has a private
cell. After endpoint deductions let c be the remaining required
small weight. After d choices the unchosen weight is at least
c−8d. When another choice is required the denominator is positive.
Weight each choice by its length divided by c−8d. Summing the
last choice and working backwards gives total weight at least one.
The three complete triples have a separate charge and require
j+2 at least 7, 6 or 5 at the respective widths.

Only a nested near endpoint can share a simultaneous request.
For its age z ≤ 5 enumerate six oriented target bits and one
helper bit. A first one at f ≤ z+1 frees j+f with weight 2^−f.
With no one, the helper bit gives a compulsory arrival or immediate
non-arrival, each of weight 2^(−z−2). These weights sum to one.
The estimate is uniform over the remaining route for each fixed
choice. The free case replaces a cost by one and keeps the
resolution mask. The compulsory case changes the run law and
uses one of the fourteen arrivals.

In [First §§6–8](Uniform2754WorkerThreeEarlyFirst.md), with k
entering centers and r additional arrivals, the block price p
contributes the product of max(0,p−k−i)/2048 for i = 0,…,r−1.
Only the entering and earlier additional labels are deducted.
The compulsory arrival uses its separate bit and run. Carry the
last three block flags, setting the new
bit for an unresolved slot j < t ≤ 35 even if freed. For j ≥ 26
the truncated image inequality of [DeepMiddle §§1–2](DeepMiddle.md)
preserves the small-list requirement. At each original guard flag
add the following numerators once.

| j | 26–27 | 28–31 | 32–33 | 34 | 35 |
|---|---:|---:|---:|---:|---:|
| Triple | 0 | 0 | 3 | 3 | 15 |
| Other | 0 | 3 | 3 | 63 | 27 |

In particular the other charges at 34 and 35 are
⌈22+26·31/15−13⌉ and ⌈403/15⌉. These are guard increments.
A first site at 44 still has the ordinary price.

The forward test uses [EarlyCheck.advance](scripts/Uniform2754WorkerThreeEarlyCheck.py).
It splits transitions by first crossing and tracks two values at
each count and flag. One is available for a single modification,
the other already includes its default or one modification. If A
is the ordinary transition and B the weighted sum of modifications,
the update is (v,z) ↦ (vA,zA+vB). The initial second component is
the default multiple of v. Only the second component on paid
paths is collected. Exact-mask weights round up at shift 320 and
each unnormalized forward step rounds up at shift 256. This
directly bounds the positive bracket sum.

The 27,880 forward computations reproduce all 102 original integer
prices. At (32,29) alone insert 4 before 5 in both ranges.

| Range | Original cap | Deduction | Revised cap | Forward price below |
|---|---:|---:|---:|---:|
| 0–25 | 48,351,916 | 1,518,252 | 46,833,664 | 46,833,662.780 |
| 26–35 | 1,397,158 | 29,459 | 1,367,699 | 1,367,698.589 |

The First comparison includes W S(34,19). The Middle comparison
uses just the retained sum. The respective caps total 388,974,387
and 9,256,927 ticks. The consumer pays the separate marked spill
of 21,242 once. The direct comparisons above need no subtraction
of one probability upper bound from another.

## 5. Final dates

Here the event is unrestricted. In [DeepFinal §1](DeepFinal.md)
pull `unitCap` through the average once. At stop 40 the region
inequality prices degrees 3 to 10 and a separate residual. At
stop 44 it prices the sum of all nine pieces. Individual physical
pieces need no comparison at this stop.

The new contraction uses the [joint prefix](Uniform2754WorkerThreePrefixFold.md)
and [guard tables](Uniform2754WorkerThreeGuard.md). Keep the center
count c together with the recent count a and two high-rate counts
h,z. The reserve product is already in that joint mass. Only
noncenters are selected with positive weight. Their nonselected
lane factors may be put back since their normalized constants are
at least one. Keep the original center factors, including a possible
zero constant. The same argument applies to the loss term with
weight 2E₀ and profile (q,3,1), using separate maxima over c for
the two terminal prices. Replacing old lanes by recent lanes at
fixed c increases the polynomial coefficientwise. No ordering
of prices in c is used.

Three checks recompute the terms in [Retained H1 §4](RetainedH12752.md).

* Compute selection coefficients by Newton's identities. Power i
  sums to q−a + (a−h−z)2^i + z4^i + h8^i. Check exact divisibility
  at every degree and evaluate the sum of coefficients at one.
* Apply the center shifts to the terminal table first, then the
  recent shifts. For the q−a old lanes sum binomial diagonals,
  starting at row zero or one for the off or carried contribution.
  Every live index satisfies i+r+b ≤ q+1 ≤ 46.
* At a right endpoint x with preceding endpoint y, recurse on
  every interval covering x whose left end exceeds y. The next
  right end strictly increases. Start from (y,x) = (−1,0) and
  keep the number of paths, the number ending at generation zero
  and the sum of 2^g for final generation g, all by length.
  At j = 39 the off term vanishes. At earlier dates subtract
  the generation-zero count from D times the number of paths.
  At stop 44 double both terms from degree 11 on.

At stop 40 the residual uses the exterior factor min(1,2q/2^(45−j))
and twice the path count, with the loss paid there too. At stop
44 combine all degrees ≥ 11 **before** the last ceiling. In either
case take nine ceilings per (k,q,j). All 3,672 integers match the
reference digest. All 408 sums match `dateCap` at row 3(j−36)+k,
column q−29. The totals in date order are

    39501586 20972593 11118340 8579399 16184995 8411261 5758921 4434841

and sum to 114,961,936 ticks.

## 6. Reproduction

From the repository root with Python 3.11 or later run

```sh
audit=docs/reduction/scripts/Uniform2754WorkerThreeRetainedH12752.py
python3 -IB "$audit" --sweep
python3 -IB "$audit" --low
python3 -IB "$audit" --dates
```

The default is Sweep. Use `--all` for all three commands together.
Dates builds the prefix generator with a C++17 compiler supporting
128-bit integers and Boost.Multiprecision. A saved joint transcript
may instead be supplied with `--joint FILE`. Its complete digest
is checked. The order is load 29 to 45, then width index 0 to 2,
then date 36 to 43.

For a direct comparison with the source columns append
`--lean-src DIR`, where DIR is the `src` directory at
[`b25a597423`](https://github.com/bramcohen/shrincsplus-ring-golf/tree/b25a5974233cdc4dcb4c464ade2b572f0a74363d/src).
Without that option the script checks the same ordered Sweep
columns and original First and Middle pairs by digest. It also checks the final labels
by digest. In both paths the physical inputs remain those of the
cited papers.

For the other direction of the First and Middle check run

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py --full
```

Successive differences of the two cumulative totals agree with
all original pairs. Its special-pair savings give the deductions
in §4.
