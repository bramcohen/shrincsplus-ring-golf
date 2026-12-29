# Packed rows for the shifted Walk

## Approach and estimate

For [the front](RetainFrontBridge2752.md), keep the grouped shifts
outside the packed evaluation. Only roots change. For
[the rear](RetainRearBridge2752.md), use the same 53D+4 bits per
digit as in [the two-wide reader](RetainWarmLink2752.md), with
D the requested maximum degree. Use one full square of side D+1
per degree plus one zero row for the packed increment. This avoids requiring any reflection or quadrant
reconstruction for the four-wide case.

The [check](scripts/RetainShiftPack2752.py) finds 36,652 distinct
front schedules across loads 6 through 28, all first slots, masks,
counts up to load and groups zero through four. Multiple masks
can share a schedule. At D=28 an uncompressed square stack has
24,389 digits, each of 1,488 bits, or 4,536,354 bytes. With the extra row the working word is 4,692,780 bytes. The
four-wide budget fits with 173 units between its largest bound
and the strict limit.

## Grouped front

Use an arbitrary first slot d. Give it the usual start root at
count k minus μ times two to the power d+1. At every early
slot 4+i with i>d, use the usual invoice at time 29+i and count q
minus μ times two to the power i+1 if present, and zero otherwise.
All subtractions truncate. The new roots remain at most 512.
The zero-root and anchor steps of the unshifted proof are
unchanged. Induction on the suffix thus identifies the shifted
row with the existing front stack for these new roots. The
front book theorem is parametric in the roots. Apply it with
a successful check on both sides at this shift. Then take the
maximum of the extracted digits over μ=r+t, from t=0 through
min(r,k−r). Equality follows by induction on this upper limit.
The maximum must act on individual digits.

## Rear budget

Write B=2^21. For a level with fields a,b,c,e use the mass
max(a,194b)+b+max(c,194e)+e. The pad is at most 194 for q≤28.
For one mass m transform k to the ceiling of kB/(B−m).
Equivalently the new bound u satisfies k≤u and kB+um≤uB.
Use this operation in reverse level order, starting at 1024 for
a single slot or at the suffix bound for composition. With
the four-wide fields the exact integer checks are

| slot index i | total mass | single | suffix input | suffix output |
|---:|---:|---:|---:|---:|
| 3 | 1156988 | 1848 | 1024 | 1848 |
| 2 | 827286 | 1556 | 1848 | 2804 |
| 1 | 1378106 | 2098 | 2804 | 5735 |
| 0 | 1871482 | 2899 | 5735 | 16211 |

The total in each slot is at most B. The policy is absent from
these calculations. For an omitted slot just raise the suffix
bound to its tabulated output. For an active slot use
WarmFeedBudget2752.feed_bound at its input and the slot root.
Starting with the unit row proves a bound strictly below 16384
at every stage. By the small-digit lemma the stated bit width
therefore suffices.

## Rear calculation

For an active slot the two requests use the original mode and
its ordinary mode (no special pad at degree zero). In both cases
the single bound and the mass sum certify the level budget.
The layout uses D+2 rows, keeping the first D+1, and D+1 columns. The extra row catches any shift of the last retained row, and the horizontal shift begins below degree D so cannot overflow. At degree n≤D the row D+1 is zero by the orientation test. Thus masking the extra row does not change the evaluated plane. Use
WarmJoin2752.root on a successful plan with this layout and
the ordinary mask operation. It gives the packed sheets with
degrees descending. Reverse the D+1 planes, retaining the order
within each plane. Each plane fits by the single bound, and the
whole square is retained. Thus this gives exactly the increasing
degree evaluation of the single-slot row. The same argument
works at degree zero.

For any already evaluated suffix use the product of
WarmRead2752.product_eq. It multiplies its constant plane by the
first word and the remainder by the ordinary word and reduces
modulo the radix raised to D+1. The required support follows by
induction from the unit and the feed support lemma. The suffix
and output fit by the table above. An inactive slot leaves the
word unchanged. Induction yields the evaluation of the natural
rear fold, since each 521-step cook equals its fuel-free output.
The initial evaluation is one. Extract a digit at degree n≤D,
with both indices at most n. The read theorem and the rear
identity give the original ticket value at that index. This
argument requires a valid plan for each requested mode and
active root.

## Lean cost

Check the mass lists independently of q and policy by mapping
cost over the natural entries. Only four closed lists of length
at most eight are needed. Keep D, the masks, policy, plans and
all words symbolic. Apply the composition argument four times
to suffix bounds, splitting on the current mask bit only.
The front maximum needs no evaluation at any concrete shift.
