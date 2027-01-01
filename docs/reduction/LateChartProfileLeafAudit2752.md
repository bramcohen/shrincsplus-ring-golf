# L.4.5 late chart and shape profile audit

**SOUND** by source inspection at
`0f2ed543ee1346be7121a642dc584fe29b60a3f6`.
The row contains two independent statements. `audit41` in
`Uniform2752NativeChart41Fast` proves `Audited 40 chart41`.
`shapeBound` in `Uniform2752LateProfilesFastDP` proves
`(templates h m).card ≤ shapeCount h m` for
`2 ≤ h ≤ 11` and `m ≤ 30`.

## Chart

The audit asks for equality with `Census.Packed.price (2^72)`
at each admitted degree and each a, r with degree + a + r ≤ 28.
At p = 40 the degree range is 3–17. The 375 flat entries
encode fifteen degree rows with a 5 × 5 grid each. The
admitted triangle a + r ≤ 4 has fifteen pairs per degree,
so 225 slots use the formula and 150 are set to zero.
The safe array lookup index for the triangle is
`(d - 3) * 25 + a * 5 + r`. Quotient and remainder by 25
recover the degree offset and pair index, and quotient and
remainder of the pair index by 5 recover a and r. The due
table is 6 × 5, including the a + 1 predecessor lookup.
All those lookups stay in range.

In the triangle the cell is the natural ceiling of the
exact rational late price times 2^72. The two terms use
`first 40 d * due 40 a r` and
`second 40 d * due 40 (a+1) r`.
`lateEq` supplies the equality with the scalar coefficient
before rounding. Outside the triangle `Census.cut4` gives
scalar coefficient zero, so the zero default is correct
where the audit requires it. The chart consumer selects
`audit41` at the same p = 40 in `cachedOk`.

## Shape count

The reference `packed h l r 31` has the terminal unit
digit at r = 2^h. Its legal continuations are at strictly
larger r, and the recurrence shifts the sum by one radix
after discarding contributions beyond the first thirty
child digits. `stepH_valid` is precisely this recurrence
with the supplied later row substituted. Integer lookup
is an exact wrapper around the same argument, including
negative indices.

For `blockH`, the invariant is equality to the reference
for all r in the already-built suffix through 2^h.
A one-point block retains the old row above its point and
uses `stepH_valid` at the point. In the recursive case the
later half is built first and supplies the invariant for
the earlier half. Starting at the terminal row and sweeping
back to zero yields the packed value at (-1, 0). The array
stores one such value per h from 0 to 11. The requested digit
then agrees with the reference, and `general` bounds the
template cardinality by that digit on m ≤ 30.

The recorded `L.4.1` dependency occurs in the lexical
import closure of the chart. The profile recurrence reaches
the exact packed decode via `Uniform2754ChainLateProofDecode`,
with no dependency on `FastEndDP2752` in its import
closure. Both sides retain their existing consumer types.

No VM build or axiom result is claimed. Certified value and
Lean source deltas are zero.
