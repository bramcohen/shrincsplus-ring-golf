# Width and rear-mask splits for the grouped retain row at 2,752

## Approach

Start from the rational grouped expression in
[RetainGrouped](RetainGrouped2752.md). Keep the root width through
steps one and two. In the rear mask sum, separate the empty mask
before bounding any of the other terms. The two changes expose the
indices where the refined numerical estimate needs more information.

## Estimate

At the rational level both operations are identities. There is no
loss at any load. The trial total of 1016.573717 µG for the direct
rows is a target for the subsequent integer comparison. Neither
that comparison nor a bound on the terminal charge follows from
the identities here.

## Width calculation

In the installed account let u be the width at the root, one of
16, 32 and 64. The rate at step zero is 1. At steps one and two
`current u b` is u/(u−1). In particular, if F positions are free
and exactly e activate, the free factor at either step is

    choose(F,e) u^e / (u−1)^e.

This exponent counts only the free activations. The two older
groups are selected independently by dual scans at rates 4 and 2.
Their counts enter the number of activations, but do not enter e.
The rate identity follows directly from the six values of
`current` and the formula follows by taking powers of a quotient.
Keep the actual width at the later steps as well. A later comparison
may replace those rates by common upper bounds.

## Rear masks

Let R(v) denote the response to rear mask v at a fixed surviving
count c, including the positive part. Write D(v) for the maximum
of its rear charge over the allowed count of age-two picks.
The definition of the maximum starts at zero, so D(v) is
nonnegative. The exact contribution is

    D(∅) R(∅) + ∑_{v ≠ ∅} D(v) R(v).

If U bounds R(v) on the nonempty masks, the second term is at most
U times the sum of their D(v). No hypothesis on R(∅) is needed.
This also permits using every individual rear response when no
pooling is wanted. Interchange the finite c and v sums before
applying the split. Substitute in the bill, the two binomial
splits and then the prefix recursion. The recursive equality
follows by induction on the number of remaining steps with the
state generalized. Therefore the bound on the installed row has
the same single lower-load hypothesis as the original theorem.
