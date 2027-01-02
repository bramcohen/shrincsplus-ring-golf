# RP-2. Recompute weighted recipe cells with growth coverage

`Uniform2754ChainLateProofDpSharedRows` uses a separate
weighted supplier from the rank-price trees. Each suffix
recipe stores excess, tail ratio, and packed cells and
vertices. A possible replacement keeps the excess and
ratio sequences and generates cells and vertices backward.
The checked interface remains `Fast.Shared` at the
original factors, loads and receipt caps.

## Local reserve requirement

Fix a date t, its exact next table D, and the installed
recipe excess e ≥ 0. For each checked low-count cell,
form the exact polynomial q from `Frame.full`, with
`y = row.lanes − (k+2*p.toNat)`. For an integer x from
zero to y, write

```
g_e(x) = 1 + x*e + choose(x,2)*e^2.
```

This is `lower x e` in `Quad.eval_reserve`, and is at
least one. A nonnegative v passes the reserve inequality
at every x precisely when

```
v ≥ max(0, max_(0≤x≤y) q(x)/g_e(x)).
```

This follows by dividing each comparison by the positive
`g_e(x)`. Any outward representable rounding or later
increase preserves these inequalities. After fixing the
final cell, choose an integer minimizer of its reserve
quadratic on `[0,y]`. If the quadratic is convex, the
adjacent differences have the required signs at an
interior minimizer, with only the appropriate one-sided
condition at each endpoint. A concave or linear reserve
needs only the endpoint checks. Thus the selected vertex
passes the original `Poly.check` using `vertex_ok`, if
the resulting cell and vertex are encoded losslessly.

## Repair the earlier date's growth check

The local reserve inequalities alone give no growth test
for using the constructed table at date t−1. In
`Recipe.checkGrowth`, let a be that date's positive
`Table.phi` and let z be its candidate `Recipe.shift`.
Both are fixed by the retained excess and ratio choices
and the current L coordinate. First require the existing
scalar tail comparison, and take z > 0 for this repair.

Fix p and f, and write V(c) for the current d=0 table
column. Expanding the five iterations of `Table.avg`
by Pascal induction yields

```
T(c) = 2^(-5) * Σ_(j=0..5) choose(5,j) * a^(5−j) * V(c+j).
```

The required inequalities are `T(c+1) ≤ z*T(c)` for
c = 0,…,4. Solve them in the order 4,3,2,1,0. On the step
for c, `T(c+1)` uses only entries later than c and `T(c)`
has coefficient `2^(-5)*a^5 > 0` on V(c). Thus raise V(c)
only as much as needed to satisfy that affine inequality,
rounding it outward where needed. At c ≤ 4 this amounts
to raising its base `Recipe.cell`, divided by its fixed
positive crossing factor. It preserves the local reserve
because that base cell only increases. Already checked
indices larger than c use no V(c). The tail starting at
index five is unchanged, so its `grid_tail` comparison
continues to use the same `nextRatio`. Each pair (p,f)
can be repaired independently. Recompute the vertices
of the raised cells afterwards.

This construction makes the cell and growth checks
compatible whenever the retained scalar comparisons pass
and the required cells can be represented. The table
`L` coordinates, check domain, tariff factors and
`Suffix.extend` obligations stay the same. At date zero
no earlier growth repair is needed. Every constructed
suffix must still pass `Table.initial` against the
existing cap at each load served by it. Greedy growth
repairs can raise that price, even when the old recipe
passed, because some coefficients in `z*T(c)−T(c+1)`
have mixed signs. The old receipt gives no automatic
numerator credit to the recomputed cells.

For a concrete growth example, take a = z = 1 and a
constant tail `V(j) = 1` for j ≥ 5. The old column
`(16,16,16,0,2,1,1,…)` passes all five growth checks.
The coefficients of `32*(T(c)−T(c+1))` at positions
c,…,c+6 are `(1,4,5,0,−5,−4,−1)`. Start the repair
from the weakly smaller column `(16,16,16,0,0,1,1,…)`.
At c=4 it raises V(4) to one. At c=3 the inequality is
`V(3)+4*V(4) ≥ 5`, so it then raises V(3) to one,
above the old value zero. This example tests the growth
system alone and refutes pointwise monotonicity of the
greedy repair. The original cap must be checked on the
actual weighted recipe.

## Cost and cut ownership

The reported neon compaction of all 50 reachable
`Uniform2754LateWeightedShareR*` modules leaves about
594,861 packed bytes before any recomputation. That is a
gross ceiling for this alternate cut. It overlaps that
compaction and leaves the 447 `Shared` comparisons and
their tariff/receipt users explicit. The price-tree pilot
affects the separate `Rank.Certificate` input, so deleting
its trees does not remove these 50 modules.

The existing controls have 1,762 stage recipes. A direct
construction would evaluate at most 29 rational quotients
per checked cell and repair at most 20 growth inequalities
per intermediate date before selecting final vertices.
That trades stored cell data for substantially more
arithmetic than a supplied-vertex check. Keeping selective
cells as witnesses is also compatible with the same
checks. The cap feasibility, field sizes, surviving source
and kernel time need independent controls.
