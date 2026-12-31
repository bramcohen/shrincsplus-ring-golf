# Sharing the D1 area product at 2,752

## Approach

In the positive-count lane of D1Schedule2752 the cap, tilt, price and
point x are fixed at each length L. Apart from the final factor 5^r,
the only r dependence is the root used by the marker at each level.
Share the product by taking upper labels for r = 2, 3, 4, 5–7 and
8–28. The zero lane remains separate and rateOne removes r = 1.
This reduces the number of positive-count products from 810 to 150.
There are only four rows of noninteger labels, independent of L.

## Estimate

With the same forecast rates and moments, allowing both terminal cuts
through age three, the estimated area charge in micro-G changes from
26.591 with individual labels to 27.893 with these five bands. Using
only bands ending at 2, 4, 7 and 28 would give 32.161, above the
32 allocation. These estimates inform the choice of bands. They do
not certify any invoice or change its targets.

## Inequalities

For level i from 0 through 6 put a = 2^i − 1. At r from 2 through 7
take n = r for r ≤ 4 and n = 7 otherwise. Use the least integer w
with w^n ≥ a^(n−1) D^n for D = 4096. At r ≥ 8 take w = a and D = 1.
In all 189 cases check the integer inequality

    a^(r−1) D^r ≤ w^r.

For r ≤ 7 the grid denominator is 2^192, divisible by D. For r ≥ 8
every grid has denominator divisible by 1, including the special
eighth-root tier below one. Hence w/D lies on the actual grid and
RootGrid.upper bounds labelPrice by it. At count zero the grid
returns zero by definition. The script d1_area_bands_2752.py derives
the four small rows and checks the inequalities and grid divisibility.

Replacing a label by its upper bound increases each factor
1 + p (B^d − 1) (1 + x label) because B ≥ 1 and p,x ≥ 0.
The two boundary spots have d = 2^(h−1−i). Each of the L 2^i − 1
inner spots has twice that exponent. Raise the two factors to their
multiplicities and multiply over i before restoring the tilt scale,
lane cap and x^(−r) as in D1Schedule2752. The replacement occurs
only in the area product. The lane cap itself is unchanged.
