# RP-2. Recover weighted recipe cells from active constraints

The greedy growth repair need not preserve the original
root prices. There is a conditional alternative that
keeps every cap as a constraint during synthesis and
stores selected constraint indices in place of cells.

## One rational system per shared suffix

Fix the installed row, factors, excess sequence and tail
ratios. Each L coordinate and scalar tail comparison is
then fixed. Introduce a variable for each base cell. The
crossing factor and geometric extension are fixed rational
multipliers, so each value lookup is linear in its date's
base cells. The final `Table.last` is fixed.

At each checked cell, for every integer x from zero to
its slot bound, impose

```
lower(x,e) * cell(t,k,p,d,f) ≥ Frame.full(x).
```

On the right, `Frame.full(x)` means evaluation at x of
the polynomial formed with that cell's slot bound. The
polynomial is affine in the successor base cells, since
`Frame.go` contains one successor lookup and its other
factors depend only on the fixed data. Growth checks are
linear inequalities on the current date's d=0 columns
by the binomial expansion in `LateWeightedRecipeRecompute2752`.
Add nonnegativity of all cells and the original
`Table.initial` inequality for each load assigned to this
suffix. The latter inequalities are linear at date zero.

A rational solution gives the local reserve and growth
checks, with a final integer minimizer chosen for each
reserve polynomial when a vertex is needed. An installed
passing recipe family supplies a rational feasible point
of this system. This argument allows direct rational cells
through a `Plan` interface. The fixed 68-bit recipe field
needs a separate representability check if retained.

## Existence of selected rows

The feasible polyhedron lies in the nonnegative orthant.
Minimize the sum of all cells. The objective sublevel of
any feasible point is compact because each coordinate is
between zero and that total, so a minimizer exists. Its
optimal face is a nonempty compact polytope and has a
vertex, which is also a vertex of the full polyhedron.
At this vertex the tight constraints span the whole
variable space. Otherwise a nonzero vector in their
common kernel would give feasible small steps in both
directions, using the strictly positive slack of every
other constraint, contrary to extremality.

Select a full-rank square system of tight rows. Solving
those rational equations exactly reconstructs the unique
vertex. A checker needs to verify nonsingularity, the
exact solution and the original inequalities or their
existing polynomial checks. The selected rows provide
neither a replacement for feasibility checks nor a reason
to accept an approximate solution. This construction
guarantees existence of a suitable selection whenever
the installed recipes pass. It does not require the
greedy repaired suffix to meet any original cap.

## Local selector representation

Each reserve row mentions variables of its own date and
the next date. Growth and nonnegativity rows mention one
date. All root constraints only use date zero. A nonzero
determinant has at least one nonzero permutation product.
It matches every selected row to one variable it mentions.
Encode the selected row in the position of that matched
variable. The row then belongs to the variable's own
date or the preceding one. After ordering the positions
by date, the resulting square system is banded, with
indices in neighboring blocks of at most 42 cells.

A date has at most `42*29 + 42 + 20 + 28 = 1308`
candidate rows under this construction. The terms count
reserve comparisons, nonnegativity, growth, and at most
28 load comparisons at date zero. Two possible dates fit
in a 12-bit selector. At most 1,762 stages with up to
42 cells each gives at most 74,004 selectors, or 138,760
characters with five characters per 32 bits before the
scalar data, directory, exact solver and checks. This is
a representation bound only and overlaps the roughly
595 KB post-neon weighted recipe cut.

Band locality controls the input sparsity, but large
intermediate rational numerators or elimination fill may
still make exact reconstruction too costly for the kernel.
The proof gives no precision fit or timing claim. A
pilot would need to find a suitable active basis offline
and test exact reconstruction at the unchanged `Shared`
boundary with the original loads and caps.
