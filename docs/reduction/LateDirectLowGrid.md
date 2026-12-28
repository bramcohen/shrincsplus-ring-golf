# Low degrees in the late direct check

## Approach

The detailed part of the six-degree split only uses degrees below
`m = 6-k`. For a radix R, evaluate the product of the factors
`1 + a E + b T` at `E = R^(m+1)`, `T = R^m`.
This puts the coefficient for e selections of E among d total
selections at digit `m*d+e`. The test must bound the product at (1,1)
strictly below R. This bound can be checked per row.

## Estimate

With m at most six, the distances between successive degree starts
are at most six digits. Even at d = m-1 the last position is
`m*m-1`. An exhaustive check of 478,212 comparisons of positions from
counts through 28 found zero collisions with requested positions.

## Proof

Each pick has a nonnegative integer weight. The product expands to the
sum over picks of that weight times the radix to the indicated power.
The sum of all weights is the evaluation at (1,1), so no digit of this
sum has a carry. At degree at least m the first possible position is
at least m squared. Below m each remainder e is strictly less than m,
so the quotient d and remainder e identify the two counts uniquely.
This gives the same finite sum of weights as the existing rectangular
encoding, which uses a stride of n+1 for the second count. When m is
zero there are no requested positions.
