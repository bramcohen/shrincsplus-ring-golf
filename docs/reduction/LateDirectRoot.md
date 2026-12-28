# Block zero of the late direct test

## Approach

Specialize the first transition before evaluating the tests for the three widths.
At load n the starting state has k occupied positions, three empty cohorts
and age three. Its invoice is zero. Use only family zero of the short bank.

## Estimate

The replay in scripts/late_direct_root.py agrees exactly with the six-cut
numerators for all 66 cells. It evaluates 1,221 terms and the largest raw
value has 1,921 bits, below the 4,096-bit marker.

## Proof

Both old rates are zero at block zero. Each of the n−k factors is therefore
one at every evaluation point. In base two the packed polynomial is one.
For a degree d and e ≤ d its slot is e+(n+1)(d−e), strictly positive
whenever d is positive. Thus only d=e=0 survives. The pooled sum starts
at n+1 and vanishes.

With D the denominator and W sixteen times the block radix, the surviving
term is Dⁿ Wⁿ⁻ᵏ times the bank product at (k,0,0) on the next full page.
Here k ≤ n ≤ 28 admits the certified family-zero lookup. Apply the ordinary
marker test, charge rounding and binomial weights to these terms. Equality
of the raw values transfers both the strict tests and the final sum.
