# Integer checks for terminal levels

## Approach

The [degree lanes](LateDirectTerminalReuse.md) use upper bounds on
the integer levels. Use one denominator for each family of end values.
This lets each level check compare two integers. It avoids reducing a
rational sum separately at each degree and count.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_level_scale.py`.
The [script](scripts/late_direct_level_scale.py) checks the exact ceiling
and the rounded inequality on all 22,761 entries. The largest of the
two integers compared uses at most 1,269 bits for dates 32 through 35,
706 for dates 36 through 39 and 186 for dates 40 through 43. All
16-significant-bit charges agree with the prior calculation. This is
a change to verification only and costs no additional ticks.

## Math for the proof

Let W = 32400, R = 2025, I = 1020⁵ and L = 2⁷². Write

    Z₈ = W⁵⁸ R² I,    Z₄ = W²⁹ R I,
    X(a,r) = Z₈ final8(a,r),    Y(a,r) = Z₄ final4(a,r).

For a+r ≤ 29 these are integers. Recover X from the signed result
numerator by multiplication by W^(58−2(a+r)) and Y from the previous
numerator by multiplication by W^(29−a−r). All multipliers are positive.
The extra argument at total 29 is needed when a+r+d = 28 and q = d.

For date j < 36 put D = 2^(35−j). Let v(q) be the q-th digit of the
early polynomial at its certified radix. Define

    B(a,b) = 256 X(a+1,b) + (D−1) (256 X(a,b) + X(a,b+1)).

A candidate integer z bounds the level exactly when

    L d! Σ_{q=0}^d v(q) 1024^(d−q) B(a,r+q)
      ≤ z · 2 · 1024^d · D · 256 · Z₈.

Indeed B divided by 256 D Z₈ equals the base price. Substituting the
early coefficient d! v(q) / (2 · 1024^q) gives the displayed comparison
by clearing the common denominator.

For the remaining dates write x,y for four times the two coefficients.
The script checks integrality and nonnegativity for every pair. Through
date 39 compare L(x Y(a,r) + y Y(a+1,r)) with 4 Z₄ z. From date 40
replace Y by the invoice numerator and Z₄ by I. In every case a
positive denominator permits the same comparison against the natural
ceiling. The Python check also divides upward to recover the exact level,
including zeros. Lean still needs the links to the certified end tables.
