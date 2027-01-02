# A scalar budget for the canonical core cell

The third field of `Core.cell` is the sum of the scalar increments
`weight * maskTotal`. The inner fold adds that increment in both tag
branches. The outer fold only adds the inner sum for a row satisfying
the existing exit test. Project both folds to their third field and
rewrite addition folds as sums. This makes the packing guard a scalar
inequality independent of the ordering of the rows or the choice of tag.

## Site cap for the field argument

The existing calculation still has headroom with the looser candidate
site cap `2^18`. This is a sufficient packing cap. The installed rate
vectors still need a proof that they obey it.

For a selected table index `i`, the bound on the sum of its sixteen
ceiled fields remains `L / (1024^i * i!) + 16`, with `L = 2^320`.
At site cap `2^18` a falling factor divided by the installed width
32 is at most 8192. With `D = coreK.den`, the forced weight at
arrival count `m` is at most `D * 8192^m`. The plain zero-arrival
term has weight `D`. A plain positive count has at most four weights
each at most `D * 8192^m / (4096 * m)`, using
`D = 4096 * lcm(1, ..., 14) * 32^14` and the bound on each falling
factor. Its table index is `m - 1`.

In either branch the non-rounding part at count `m` is at most
`D * L * 8^m / m!`. The sum at counts 0 through 4 is exactly
`297 * D * L`. The combined ceiling increments are at most
`5 * 4 * 16 * D * 8192^4`. The total is below `2^429`,
with two bits to the installed `2^431` field guard.
The exact integer and rational figures are replayed by
[joint_ledger_cell_budget.py](scripts/joint_ledger_cell_budget.py).

That replay also counts the finite installed case domain by decoding
the 75 base-six plans and applying the corresponding ordered cap
lists. It measures 9,704 distinct cases with 50 to 241 cases per
width/load pair. Each computes four vectors of 44 nonterminal
arrival sites, for 1,707,904 entries. These counts size a possible
finite certification route. A run checking the actual rates at all
of these entries has not been completed here.

## Turning the rank-volume bound into an integer mask budget

For each mask-table denominator `d`, the integer ceiling satisfies
`d * cdiv x d ≤ x + d`. This follows directly from
`(x + d - 1) / d * d ≤ x + d - 1`. Sum over the sixteen masks.
Conservation identifies the unrounded numerator sum with the product
of the exit mass and `M.law`. An exit restriction can only remove
atoms from the unsigned population. The existing token-volume bound
therefore gives

`d * fieldsTotal ≤ volume * M.law + 16 * d`.

For the canonical constants, write `N = n * (16*n)^(c+i+forced)`.
Then `d = N * 4096^i * i!` and `volume = N * 4^i`.
For each of the five possible table indices, integer multiplication
checks

`4^i * 2^320 ≤ (4096^i * i!) * cdiv (2^320) (1024^i * i!)`.

Scale this inequality by `N`, add the ceiling allowance and cancel
the positive denominator. The resulting integer upper bound is
`cdiv (2^320) (1024^i * i!) + 16`. Its extra rounding allowance
relative to a rational division is less than one more unit per weight.
The replay and the scalar Lean budget allow 17 units per weight and
still give the strict bound below `2^429`.
