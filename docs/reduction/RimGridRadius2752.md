# Two ways to populate the early grid

Consider FusionEarly34DataClosed2752 on S. Keep the late
comparisons, the early pass proofs and the final early panel.
This note justifies zeroing 645 cells and prices the alternative
of computing every remaining cell from the late jobs.

## Why zero extension works

For a sorted active cut v, keep T(v,c,h) exactly when
c+h+loss(v)≤34. Use zero elsewhere. Let U be this grid.
Then Adaptive.needs 34 T U holds by definition. The late panel
types only request the kept entries. The early output agrees
on c+h≤34 by Adaptive.run_radius with early_charged, using
plain_eq and the same grid symmetry for both grids. In particular
the result concerns the complete early sum. Individual job
contributions need not be unchanged. Every entry needed at 28
in RimSharedGrid survives since loss≤4.

There is a separate check on the early jobs themselves. A
zero replacement can only reduce the maximum absolute entry
of each shelf column, by induction on columnShift. The second
field of source is this maximum. In plus the bounds add, and
in scale they multiply by the absolute scalar. Unfold weights
or rewrite quick by quick_eq. Each resulting column bound
therefore weakly decreases. This preserves safe and hence fits.
If an old column passed quiet, its bound was zero. The new
bound is then zero. By validity of the new weights all entries
of its sequence through degree 34 vanish, so its signed reverse
packing is zero as well. This preserves quiet at every old
offset, even when high coefficients used to cancel. The job
length test is unchanged. Thus Direct.pass remains true.
Recheck the actual closed terms. No predicate on a final
answer is weakened by this argument.

## Regeneration alternative

Populate the 4395 kept fields by the eight complete late tree
answers, with the same 56, n=34, w=1024 and trim table used
in the closed route. Generate the data ahead of kernel checking
as in the existing evaluated rank tables. The resulting constants
must still pass the **same** late answer comparisons. Thus the
producer need not be trusted for correctness. It is acyclic
because the late answers use trim, independent of this grid.

For an efficient producer group jobs by frontPattern. Cache
compressed w p c f for one pattern at a time, using compact p
once. For each associated job cache columns at b through its
cut radius. For offset s put d=34−loss(v)−s. Accumulate terms
for c,f≥0, b≥s and c+f+b≤34−loss(v) into entry (c,f+b).
The multiplier is choose(f+b,f) times 32400^(34−c−f).
Subtract the second component of terms from the first before
multiplying in integers. This is Adaptive.prune with the same
upper limit on f, reindexed by b=h−f. The empty range h<s
has value zero. At c+f=t the number of products is
(t+1)(d−t+1). At each pattern the maximum d determines the
triangular rank cache. Discard that cache before the next pattern.

## Costs

Run `python3 -I -B docs/reduction/scripts/RimGridRadius2752.py`.
SHA256 of output
`3b9ac08556e81137c71dd191c4a039f73ec3c35b4cdfdabe417adf680deea58c`.
At 315d20a4c the 2530 jobs use 1104 patterns and 572450 rank
cache entries for 13755994 products.

* G9.3 neutral 0 μG. For the stored alternative the magnitude
  payload goes from 749727 B to 649968 B by zeroing, or to
  433269 B with normalization. Keep the 55000 B S8 reader
  allowance including radius and scale selection, +1 s,
  medium risk. Saving 316458 B is close to the projection
  for the surviving grid in SS2. No extra credit against SS2.
* For regeneration remove 749727 B and allow 40000 B for the
  new producer, retaining the old reader allowance for glue.
  Neutral 0 μG, −709727 B after S8, high risk, +1000 s.
  At 40 μs per product and 500 μs per rank entry the two
  loops cost about 836 s, leaving 164 s for setup and columns.
  These are assumed rates for one producer run. The comparison
  checks are already in the base. For a conservative increment
  deduct 40% of all 872024 B in SS2, leaving 360917 B beyond
  that slot. No overlap with the separate unused expected
  constants. Do not add either option to the earlier scale-only
  cut on this grid. With time scarce, the stored variant can
  buy back the extra producer work for 393269 B.

Neither estimate is a Lean measurement. The final bundle must
ensure the evaluated table is materialized once, and the
eight panels and the early comparisons are all still checked.
