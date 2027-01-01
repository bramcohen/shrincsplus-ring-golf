# Pricing dominating states on the forty Product cells

Use the [stopped induction](ProductStop2752.md) with D given by
forward closure from the positive detailed roots. Keep q, width, date
and price lane external. At each date retain only a key. For every
detailed input in a key's fiber compute its own complete row, including
its own discard amount, old count, quota, shifts and legal exits.
Use the already merged page on each child. Then take a separate
maximum for each output lane across the rows of this fiber. In
particular the maximizing state can vary with the lane. Every
original row is bounded by this choice. No illegal representative
needs to be reachable.

Formally local_le applies to each original state with successors in D.
The proposed common entry dominates every individual step by the
definition of maximum. Since division rounded up by a fixed positive
denominator commutes with a finite nonempty maximum, it is the least
common integer upper bound given those successor values. The same
argument applies to the rounded terminal rows. Backward induction
therefore produces the least such pages for this recurrence and these
keys. The conclusion is about mandatory pointwise domination at every
retained read. A different bounding argument with offsets or a
different physical relaxation may give another price.

The script packs positive lanes in base 2^256. The zero lane is a
separate upper bound on every lane by induction from the guard,
nonnegative weights and preservation by maximum. The accumulator
check on this bound suffices for no carry even after adding the
rounding bias. To take a maximum of packed x,y add 2^255 to each
digit of x before subtracting y. Inputs are below 2^188 so no borrow
can cross a digit. The high bits indicate x≥y. Shift them down and
subtract the resulting indicator word from its shift by 256 to make
a full selection mask. Padding uses the merged boundary lanes.

Run [ProductMerge2752.py](scripts/ProductMerge2752.py) from the repository
root. Each cell prints q, width and five fee differences in billionths
of a μG rounded up, in table order. Total differences are rounded once
after exact rational weighting. The first case checks the pinned
Product subtotal in CandidatePinnedBounds, before aligned terms or
other families. Arithmetic uses the pinned fee law throughout.

| Retained key | Dated keys | Fee μG | Mean μG | Extra fee μG | Extra mean μG |
|---|---:|---:|---:|---:|---:|
| k,x,y,h,w | 460,999 | 9,445.010844633 | 27,802.602123923 | 0.000000000 | 0.000000000 |
| k,x+y,h,w | 158,630 | 16,780.106994976 | 35,934.785575197 | 7,335.096150343 | 8,132.183451274 |
| k,x,y,h | 255,454 | 24,908.078080370 | 58,886.451962419 | 15,463.067235737 | 31,083.849838496 |
| k,x+y+h+w | 22,721 | 542,776.931680250 | 621,833.120562228 | 533,331.920835617 | 594,030.518438305 |
| k | 4,244 | 2,248,940.472257178 | 2,522,083.844797187 | 2,239,495.461412545 | 2,494,281.242673264 |

Output SHA256 ca30a92f2fd32a3d2b6ca7d71f827881a087cc8515e2cd23fb593736b12d203e.

Even the cheapest of the four global changes pushes the Product
mean alone above 35,934 μG. The extra fee exceeds 7,335 μG before
any other family. The smaller count-only keys cost much more.
The [guard](ProductGuard2752.md) permits exact date-specific
sharing. No budget change or replacement of the existing certificates
is inferred from these trials. This is numerical evidence with the
pinned grid, without a Lean verification of this implementation.
