# RP-2. Compare early LateDirect pages at one degree endpoint

The early interval certificate can use exact endpoint
destinations instead of maximizing over degree-dependent
destinations at every edge. The relation compares counts
across degrees directly. A checked frontier at block eight
still needs to cover the lower-degree invoices and tails.

## State relation and transition closure

Fix `7 ≤ n ≤ N ≤ 28`, a width schedule, block b and its
installed deck at capacity 28. Relate two fine states
when they have the same input bit, age, k, x, y, tx and ty,
and the lower-degree state has no larger z or tz. Each
state satisfies its own count bound and shaped tag
conditions. Relate pool states at equal flag and count.

For every admitted low grade and output of the lower row,
the corresponding endpoint transition has the same depth.
Indeed `depth` depends on b, age, j, x and y. In depth
one, the last count is the minimum of `n−j` and
`up4(x + (z if age = 1 else y))`. Both arguments of the
minimum weakly increase at the endpoint. In depth two
the arguments are `n−j−x` and `up4(z)`, with the same
conclusion. In depth three the last count is
`min(y,n−j−x)` and its tag is zero if that count vanishes,
or the shared ty otherwise. Both are ordered. The other
coordinates in the two destination windows agree. Pool
destinations are identical. This supplies a related
endpoint state for each lower-degree state reached from
its matching origin, provided the endpoint directory
contains all its admitted destinations.

## Order of normalized rate schedules

At every installed width and block, the ordinary rate
`startRate u b` is at most `1/2048`. This is immediate
from the cases of `num` and `den` using u ≥ 16.
Every nonempty position in the normalized last cohort
has both coordinates at least `1/2048`. At age one its
list has successive pairs `(4,4)`, `(4,1)` and repetitions
of `(1,1)`, in units of `1/2048`, cut off at z. At ages
two and three it is the corresponding `Packed.cohort`
list for that age's last tag, with its first pair
weakly increasing in tz where that tag is used.

The ordered source z values therefore give a matched
prefix of last-cohort positions with weakly larger pairs
at the endpoint. The y positions are unchanged at ages
two and three. At age one the shaped y count is zero.
Any reduction in the number of ordinary slots can be
matched by newly available last-cohort slots, because
the total list length is `n−k−x` at the lower degree and
`N−k−x` at the endpoint. Any ordinary slots left over on
the endpoint side can be appended. By visit commutation
we may put the matched positions first. Each pair in
that prefix is at least the corresponding original pair.
The high pooled list extends by a prefix at fixed k.

After the exact normalization the terminal deck factor at
grade `e+l` has denominator determined by `k+e+l`,
independent of n. The cut is the same for both sources
when b ≥ 1. At b = 0 all admitted lower-degree terms
are low and still pass the endpoint cut. The normalized
comparison thus follows from pairwise order, appending
positive pairs, and the related endpoint successors.
The high comparison first uses the positive fallback;
at block zero it vanishes. An induction hypothesis on
related successor values suffices. It is stronger than
comparing a page only at identical windows and supplies
the needed order through clipped counts.

## Early interval certificate

For interval `[a,N]`, choose a block-eight endpoint
frontier that bounds the true normalized block-eight
tick at every related lower-degree state. At each
endpoint state this can use the maximum of all covered
frontier ticks related to it, including its own. Supply
the same frontier guard or fallback as in the sparse
boundary proof. This finite maximum is needed only at
the frontier. The original invoices at blocks eight
through ten can still be handled by their existing
degree-specific proofs.

For blocks zero through seven, the original invoice is
zero. Use the shared constant `12/unitSize a` and the
exact normalized N transition, rounding outward to
integer endpoint ticks as in the quotient proof.
Since `unitSize n ≥ unitSize a`, the shared constant
dominates the original constant, and the normalized
transition comparison above applies. Backward induction
bounds every related lower-degree normalized page.
The original root origins at k match exactly across
degrees. Bound each original root with its own weights
and scale and check its original numerator. A common
bound on those weights can be used only after proving
the separate root weight comparison.

This certificate evaluates one early recurrence per
interval endpoint and width schedule. It retains the
frontier maximum and the original root budgets. The
dominance can raise the price, so the resulting cap
fit still needs a numerical check. This overlaps the
earlier interval and sparse LateDirect cuts and gives
no independent bytes or measured kernel cost.

## Compute the frontier maximum by a prefix scan

Fix the shared coordinates `(bit,age,k,x,y,tx,ty)`.
At each exact `(z,tz)` take the maximum of the existing
normalized frontier bounds over the represented degrees.
Use zero for an empty bucket, since frontier ticks are
nonnegative. In each of the two permitted tz lanes,
scan z in increasing order and keep the running maximum.
For an endpoint with tz = 0 use its first lane. For an
endpoint with tz = 2 take the maximum of the two lanes.
This is exactly the maximum over the ordered relation:
the input coordinates are fixed, the z scan includes
precisely the admissible smaller last counts, and the
chosen lanes include precisely the admissible smaller
last tags. One pass over the buckets and the endpoint
directory avoids an independent all-pairs search for
each endpoint cell. Pools just take maxima over degrees
at the identical count and bit.

The same grouping can be applied to the local invoice
terms of blocks eight through ten, using the exact
normalized value `(I+12) / unitSize n` in each bucket.
An upper envelope on those grouped invoices extends the
endpoint transition induction through the terminal page,
starting from zero. This alternative moves the remaining
degree-specific proof to the invoice comparisons. It
still needs the installed invoice suppliers, their
coverage, and the original root checks.
