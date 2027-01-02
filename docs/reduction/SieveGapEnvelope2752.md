# RS-22. Price of grouping sieve gaps

**Recommendation. Keep the current witnesses.** Replacing just the
interior walk frees zero exclusive BinsData files while the retained
front still uses its exact tables. Even a simultaneous replacement
cannot save the previously estimated 1.9 MB from this witness family
on the current bundle.

## Scope and measured source bytes

The 47 Uniform2752InteriorBandSieveBinsData*.lean files (34 indices,
including index 5's auxiliary files) occupy 2,083,316 raw bytes at
a466b0d9b and 63,523 at 91a2f80a1. Commit 116bc0ac0 regenerates tables.
For the affected range 1 through 28 the respective totals are 1,982,133
and 55,142 bytes. The 55,142 bytes include proof overhead that a new
route would still have to replace. These are source measurements, not
a packed-byte attribution.

The separate consumer Uniform2752RetainedFrontGaps.shape0 through
shape33 checks every binsD index. Uniform2752RetainedFrontWalkFast.keyArr
uses keyRows (binsD i), and its proof uses binsD_good. The dispatchers
in Uniform2752InteriorBandSieveBinsLookup still need the row producers
and correctness lemmas even after an interior-only change. No deletion
of ColData, SetsData, minimal sets, or short-case witnesses follows
from grouping gaps. My initial estimate applied a global compression
factor to a much larger family. I withdraw it.

## Piecewise upper bound

Use the notation of Uniform2754WorkerThreeEarlySieve.sieve. Fix q, r,
i > 0, the final size M, missing endpoint count eta and level j.
Let v(g) be the j-th level computed at a legal gap g. For a lower
gap bound l the walk charges

    B(l) = max ({0} ∪ {v(g) | g in profiles[M,eta], g ≥ l}).

This is decreasing in the weak sense by set inclusion, even if the
marker count changes or v is nonmonotone. For i ≥ t ≥ 1 group l by
a = w floor(l/w). The constant rational upper envelope on each
integer interval [a,a+w−1] is B(a). Thus for each output column c

    ∑ l, n(l,c) B(l) ≤ ∑ a, (∑ l in interval a, n(l,c)) B(a).

All coefficients are nonnegative. Sorting the combined rows by
decreasing a makes the existing running maximum implement this
expression. No witness is needed at the artificial gap a itself.
The maximum still uses actual legal profile entries. Leave i = 0
unchanged because it requires equality of gaps. Keep the short
and triple cases, the denominator, ceiling and final maxima unchanged.

## Pricing the change

Use the 200 tuned right endpoints and compare to the selected 208-sample
reference in Uniform2752InteriorFrozen. Each right endpoint retains
its legal marker choices at smaller rates as in BandSieve2752. For
each nontriple band take its first class and front_bound and round
the maximum coordinate ratio over the rate prefix up to a billionth,
with a minimum of one. Reject a positive numerator over a zero entry.
Each path has one first-date factor. By nonnegative linearity of mix
and monotonicity of maxima, this factor can multiply the band's
existing tick bound outside the recurrence. This is an upper estimate,
not a lower bound on the cost of any replacement.

The selected ticks total 2,526,828,315 plus 3,752,528 spill. The Lean
target in Uniform2752InteriorBandRoute.grid_bound is **2413.35 μG**.
The 2503.3 μG planning budget in Uniform2752InteriorFrozen is looser.
The exact baseline has only 0.00004444122314453125 μG of slack against
the rounded Lean target. The stronger unrounded tick inequality in
joint_of_schedules has no slack allocated by this comparison.

Rows count all Python bins for i = 0 through 28, including keys
that may later be skipped by a particular profile. The extra numerator
is in billionths of a tick. Divide it by 10^9 · 2^20 to obtain the
exact extra μG above the unrounded reference. Positive deltas are
overruns of this sufficient comparison only.

| First grouped i | Width | Rows | Extra numerator | Total μG | Δ vs 2413.35 | Δ vs 2503.3 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 33900 | 0 | 2413.349955559 | -0.000044441 | -89.950044441 |
| 1 | 129 | 4128 | 3230874487326673096128 | 3083615.368051217 | +3081202.018051217 | +3081112.068051217 |
| 1 | 2 | 33900 | 0 | 2413.349955559 | -0.000044441 | -89.950044441 |
| 2 | 129 | 6740 | 1095306452621381134566 | 1046978.982414609 | +1044565.632414609 | +1044475.682414609 |
| 4 | 129 | 11666 | 47455284434126155881 | 47670.235898138 | +45256.885898138 | +45166.935898138 |
| 7 | 129 | 17994 | 9068386035132488 | 2421.998242412 | +8.648242412 | -81.301757588 |
| 12 | 129 | 25723 | 0 | 2413.349955559 | -0.000044441 | -89.950044441 |

Width 2 makes no reduction in row count. Grouping all positive i
at width 129 is particularly bad. At t = 7 the comparison fits the
historical planning budget but exceeds today's rounded Lean target.
At t = 12, width 129 removes 8,177 rows with zero excess on all 9,704
bands. The affected indices 12 through 28 total only 24,225 raw bytes
after regeneration. Harvesting even that amount would require proving
the new bound and replacing the retained-front use separately.

Run `python3 -I -B docs/reduction/scripts/SieveGapEnvelope2752.py`
from a checkout containing the two source revisions. Optional arguments
are comma-separated t,w pairs. The experiment uses integer arithmetic
for all bounds and rounds only for display. No kernel check or packed
byte measurement is claimed.
