# Finite clause accounting for the installed reader

## Approach and estimate

Separate the finite arguments of R.12.5.u3 from the installed
population. The estimate is one Lean module importing Mathlib.
The input clauses may overlap. Their weights need only be
nonnegative, and the set of possible answers can be infinite.
The arithmetic below is exact.

## Worked argument

For each copy choose a witness to its clause when one exists,
and use none for an empty clause. The choice precedes the
retention test. A retained choice implies coverage. Therefore
the weight of a missed copy is bounded above by its weight
when its choice is discarded and zero otherwise. Nonnegativity
is used on covered copies whose choice was discarded.

Sum over the finite image of the choice map, grouping copies
by equality of their optional witness. Each copy contributes
to exactly one group. A retained group contributes zero,
and a discarded group contributes its full weight. In
particular none is discarded and empty clauses are charged.

For a finite missed set E, an integer budget B and a
nonnegative rational allowance δ, the bound |E| ≤ B + δ is
equivalent to a split with |L| ≤ B and |E minus L| ≤ δ for
some subset L of E. If E fits, take all of E. Otherwise take
a subset of exactly B elements. The converse adds the two
disjoint cardinalities. Subtraction is cast to the rationals
only after proving the subtracted cardinality fits.

The installed population still needs a bound on the missed
weight and a justification of any extra allowance. Both are
gaps. This module supplies no estimate of their size.
