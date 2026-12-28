# Checking the fourth terminal family

## Approach

Reuse the last prefix evaluator at family five. Check both fine
and pooled rows for every total degree through eight. Separate
each degree and incoming flag into its own declaration to limit
peak memory.

## Estimate

An isolated pilot with the shortened tables took 51 and 113 user
seconds for degrees zero through four and five through eight.
The larger batch used about 6.9 GiB. These are pilot measurements.

## Proof

For each split of the degree, the fourth family uses the true output
of prefix family five. Its two terminal lanes are tag zero plus twice
tag one, and tag two. The identity follows from the digit bridge in
`LateDirectTermRead`. For each degree d and incoming bit, the test
runs through all k with k+d below nine. It compares both fine lanes
for k below four and the binomial sum of both lanes for every k.
These are the hypotheses of `term_fine` and `term_pool`. The two
ranges are disjoint and cover all d below nine.

Generate the two modules with
`python3 -I -B docs/reduction/scripts/late_direct_fourth.py 0 5`
and the same command with arguments `5 9`.
