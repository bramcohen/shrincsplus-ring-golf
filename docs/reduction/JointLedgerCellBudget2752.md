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

## Integer bounds on the emitted weight rows

For any natural upper bound `P ≤ u * R`, each truncated falling
factor is at most `u * R`. Induction gives the product bound
`fall P c u d i ≤ (u * R)^i` for either starting offset `d`.
The existing `compulsoryScale` identity multiplies the actual forced
weight by `u^i`. Substitute the product bound and cancel that positive
factor to get `D * R^i`.

For a plain positive-arrival weight, also bound its singled-out
factor `p - c*u ≤ p ≤ u * R`. The existing `extraScale` identity
then bounds the actual weight times `(2*b)*(i+1)*u^(i+1)`.
Cancel only `u^(i+1)`. The resulting exact inequality is
`extraPrice * ((2*b)*(i+1)) ≤ D * R^(i+1)`. Its right hand side
yields a natural quotient bound since `2*b*(i+1) > 0`.
This uses the original indexed rows and their exact division laws.

## Reading the bound at a core cell

An ideal mask table is a mapped range in each of its three indices.
A valid lookup therefore returns the symbolic `price` entry exactly.
At an invalid entering, arrival or exit index the original nested
lookup returns the zero pair. This gives the same upper bound on the
second projection for every entering and exit index and each
arrival index below five, including unreachable zero entries.
The equality to `some` of the ideal table is used before any mask
default is taken.

## Bounds for the actual core inputs

The canonical core input now names the previously inline list of mask
tables. For the forced branch, its only possibly nonempty entry is
the forced day in the range of five entries. For the plain branch,
entry zero is the plain mask and the other four are the positive-site
day tables. An absent table reads as the zero pair. These cases give
the ideal-table upper bound at every lookup, even when the selected
site is inactive.

For a forced arrival count `m` the scalar row budget is
`D * 8192^m` times the mask budget at index `m`. For plain count
zero it is `D` times the index-zero budget. For plain count `m > 0`,
there are at most four terms, each using the integer weight bound
`D * 8192^m / (4096*m)` and the mask budget at index `m - 1`.
The maximum of the forced and plain budgets therefore bounds either
kind of row. The five row budgets sum below the installed field limit
by exact integer arithmetic.

## From row budgets to successful core construction

Apply the integer weight bound to each actual entry of the singleton
forced row or the filtered free row. The slot list has length four,
so the free row length cannot exceed four after filtering. At each row
index in a cell, taking the active prefix leaves that row unchanged.
The guard may exclude a row or keep it at its established bound.
The active count is one or five, so the scalar enclosure by the
first five row budgets applies in both cases.

Apply the existing converse of `Exact.coreSuccess` with this strict
bound at each checked cell. This gives an explicit `some` of the
original emitted rows, under the site cap. It removes the need to
guess whether the core computation's outer `getD []` discarded a
failed table. The installed `bandRates` cap remains the named premise.

## Finite checking of the remaining installed site premise

A load/width check iterates the two classes and dates below 28, keeping
exactly the dates of the installed class. For each such date it iterates
the exit caps for the selected menu. The existing `mem_cases` theorem
identifies this finite traversal with the installed case set. Each case
computes the same `bandRates` as the ledger and checks the four arrival
vectors. A row outside either array bound defaults to zero, so a
successful check gives the block-local site cap including both defaults.

The full certificate would need one successful check per load/width
pair, or a common analytical supplier. A single selected-case check
is the first kernel cost probe. Estimated remaining time is 2–4 worker
hours to measure and shard the finite checks, plus queue and kernel
time. No rate cap or full-closure timing is claimed by these adapters.

The first pilot uses width index 2, load 4, ordinary class, first
date 1 and exit cap 4. The selected menu digit is zero for this pair,
so its only cap is the load itself. Membership follows from the
ordinary date interval `[1, 28)` and that cap list. The pilot
is scoped to one rate object and its 176 arrival entries.
The count follows from the four installed flag views and 44 sites
per view. Kernel validation and its resource measurement are pending. The
`Uniform2754` Lake globs were regenerated with the repository tool.
This also reconciles the stale entries on the bundle base.

Measured on `bramcohen/cedar-joint-book-transport` at
`0bdfd9a17f992439770e18aa2a8ab7eaa9a2fb14` with
`python3 tools/build.py --plan Uniform2752InteriorJointSiteCapPilot` and
`--source-size`: this pilot imports 5,345 local modules and 110 external
modules, with seven vendored modules; its package closure contains 5,351
entries and 15,949,609 bytes. The 1,000-entry gate therefore fails for
the standalone pilot even before a kernel run. This static measurement
does not check its 176 arrival entries or settle the installed site cap.
The heavy path is already present in `Uniform2752InteriorJointLedgerBuild`:
its closure is 5,350 entries and 15,948,853 bytes by the same command.
Among its direct imports, `Uniform2752InteriorJointFirstDispatch` has
5,321 entries and `Uniform2752InteriorBandWaveCoverage` has 1,965;
`Uniform2752InteriorBandRates` itself has four. Moving only the Boolean
checker out of `LedgerBuild` would leave the selected rate computation
behind these imports. A smaller standalone pilot needs a cut through the
rate inputs as well; this is an open packaging task, not a checked proof.

Measured again with `python3 tools/build.py --source-size` on the Cedar
tail branch at `0d7400ba65a7bac0a992ea34e6d9340b2e814b71`, the
direct rate-input imports have these
standalone closures: `Uniform2752InteriorBandRates` 4/1,000 entries,
`Uniform2752InteriorBandTariffCheck` 4, the two transport checks 3 and 4,
`Uniform2752InteriorBandWaveCoverage` 1,965, and
`Uniform2752InteriorJointFirstDispatch` 5,321. These are static source
counts, not kernel timings. `bandRatesInputs` uses `Wave.coverage` from
the 1,965-entry path and the case/cap interface behind `FirstDispatch`.
Moving the current definition unchanged into a new checker module would
therefore still fail the 1,000-entry source gate. Any smaller checker
must first supply a smaller, proved path to those exact inputs; a bare
literal replacement would introduce a new equality obligation.
