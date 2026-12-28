# Four-lane suffix tables through degree 29

Use `python3 -I -B docs/reduction/scripts/three_grid_roll.py 29 4` with a C++17 compiler supporting the floating-point environment. The arguments are the total degree and the earliest cut. The policy is the [scale 1/2 rule](ThreeGridStopping.md), with the grade-zero reuse fee from [Exact](ThreeGridExact.md). This is the suffix component. It does not sum opening histories or price a row.

* Append `--named 2` to require at least two late marks at the earliest cut. The allowed counts are 0 through 3. Earlier iterations of the roll, at later dates, use the unrestricted supply.
* Append `--emit` for the earliest cut's entries in Exact's CSV format. Stored fractions represent the binary64 upper values exactly. Checks go to standard error.
* Append `--check15` for the larger rational comparison. For a small standalone verification use `python3 -I -B docs/reduction/scripts/three_grid_roll.py 5 4 --check15`.

Row 24 has 28 original labels plus the carrier. For that degree use [Wave.cap29 and valid29](../../src/Alias29WaveNumbers.lean). The ordinary table's cap function otherwise falls through to zero above 28. Degree 28 uses Wave.cap28 from the same file. These cover the suffix wave parameter only. Eligibility of the original atoms still uses the original census.

## Directed calculation

Start with the exact terminal table. Compute rank coefficients and mask weights separately by the rational routines in Exact. The rank inclusion and exclusion finishes before any conversion. Both families are nonnegative. Send the least binary64 upper value of each input to [the multiplier](scripts/three_grid_roll.cpp), moving to the next representable number if conversion rounded down. The multiplier checks upward rounding and gradual underflow, uses strict compilation flags, and rejects nonfinite results.

For each surviving count i take the tail prices T(i,A,B,C,D). Sum over j≤B, u≤C and v≤D, with h=j+u+v. Weight each by h! choose(B,j) choose(C,u) choose(D,v) / 3^v. Group at

    (h, x, y, z) = (h, A, B−j, C+D−u−v)

with x increased by y and y set to zero at 32. Independently take each rank term (k,a,mask,i) and mask term (m,e,r) with input count k+a. Require m−e at least the named threshold. Multiply the two terms and, for each t from zero through k+a−i, multiply by choose(k+a−i,t) / L^t, where L=256 at 32 and 512 otherwise. Group at

    (r+t, k, a+e, m−e).

Join these two arrays on h=r+t and add the product to (k,a+e,m−e+x,y,z) when its total degree fits. This distributes the same positive products as Exact.roll. Keeping rank and mask factors separate avoids millions of intermediate rational products per block. All rounded operations are positive sums, products, division by three or scaling by powers of two. Carry the upper result to the next cut.

## Cross-checks

For degrees 5 and 15 compare the entire recurrence against exact rational tables. At each block compare every state under all four named thresholds, continuing both calculations with their own unrestricted outputs. Zero entries must agree exactly. Require each positive result to be at least the exact value and at most 1+10⁻¹⁰ times it.

Observed maximum relative excesses were 4.92·10⁻¹⁵ or less at degree 5 and 5.70·10⁻¹⁴ or less at degree 15. At degree 29 a second calculation first assembled the unrestricted rational supply and then applied the same upward roll, instead of rounding rank and mask inputs separately. All support sets agreed at cuts 32, 28, 24 and 20. The largest relative difference over those entries was below 5·10⁻¹⁴. This last comparison is between two upper estimates.

## Degree 29, no named restriction

The last column shows one continuation entry for checking the run, rounded for display. It is independent of any opening price.

| Cut | Positive entries | T(1,0,0,0,0) |
|---:|---:|---:|
| 32 | 4939 | 1.7729399916861726e-14 |
| 28 | 40425 | 2.979806890877103e-18 |
| 24 | 272222 | 5.008206227258695e-22 |
| 20 | 272239 | 8.41736747825624e-26 |
| 16 | 272240 | 1.4147196031659342e-29 |
| 12 | 272240 | 2.3777404999271805e-33 |
| 8 | 272240 | 3.996304195080016e-37 |
| 4 | 272240 | 1.5556547472197294e-40 |
