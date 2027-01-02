# RP-2. Exact residuals over computed weighted recipe cells

There is a lossless variant of weighted recipe recomputation
that preserves the original load caps. It reconstructs each
checked cell using its reserve lower bound and a stored
integer residual. The actual residual widths determine
whether this variant saves source.

## Reconstruct a checked cell

Fix a date, its exact next table, the original excess e and
tail ratio, and a checked cell. Let

```
v_min = max(0, max_(0≤x≤y) q(x)/lower(x,e)).
```

The old cell value is `m*U`, where m is its 53-bit
mantissa and `U = 2^s / 2^160` for its stored shift s.
The existing reserve check implies `v_min ≤ m*U` by
`Quad.eval_reserve` and positivity of `lower(x,e)`.
Therefore `b = ceil(v_min/U)` is a natural with b ≤ m.
Store s and `delta = m−b`. Compute b from the exact next
table and reconstruct the original mantissa as `b+delta`.
This needs no bound on the precision of a floating-point
intermediate. The ratio maximization and the ceiling use
exact rational and natural arithmetic.

Keep the literal for any cell outside the local reserve
test unless another proof supplies its value. Those cells
can still occur in arithmetic checks. A choice per cell
between a literal and a residual can use the shorter
encoding once actual residual widths are known.

## Preserve the checked suffix

Start from `Table.last`. Induct backward. The next table
agrees exactly, so `Frame.full` and `v_min` used to
compute the residual baseline agree with the values used
when generating the residual. At each checked cell the
reconstructed mantissa equals the original. The retained
other cells, excess and ratio then give exactly the
original `Recipe.grid` and `nextRatio`. This also preserves
the earlier date's growth check without a repair.

The vertex bits affect the reserve test but do not affect
the cell's value. One can retain the original vertex or
use an exact integer minimizer of the reconstructed
reserve quadratic. With the latter choice each checked
quadratic has the same coefficients and passes again.
The initial table and every unchanged load cap are
therefore identical to the installed table and cap.

A standalone checker can validate all fields, compute the
necessary cells, and run the existing suffix and initial
checks on the result. The equality argument describes how
to generate a passing residual stream. The verifier need
not import the original literal stream or trust the
generator's claim of equality.

The kernel trades literal decoding for computing reserve
maxima on residual cells and, if chosen, reserve vertices.
No width bound on delta tighter than the original
mantissa width follows from the proof. This overlaps the
other weighted recipe routes and needs a residual-width
screen and kernel test before earning a size credit.
