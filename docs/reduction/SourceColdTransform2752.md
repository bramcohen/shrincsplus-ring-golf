# Four binomial transforms for the Walk cold valuation

Fix the cold budget N=q−k−x of the advanced state. At either of the
two d groups of [SourceTwoCold](../../src/SourceTwoCold2752.lean),
write K(i,j) for the callback on a cold cell, extended by zero where
i>25. The following reduction preserves the integer valuation for any
K on i+j≤N. In particular K can contain the original tariff ceilings.

## Selecting the maximal flags

Use y,z for the input ages and replace z by zero for d≥2. A list of
special prices for an age with tag 0,1,2,3 is respectively (), (4),
(8,4), (8), truncated to its count. This lists prices in descending
order. Every feasible choice with a prescribed number of special
prices is coefficientwise dominated by the prefix of that length.
Indeed increasing a factor price increases each coefficient, and the
other factors are nonnegative. This also handles tag 2 with only one
position, where the stronger single price is 8.

Let A be the list for y and B the list for z truncated further to N.
For a fixed count r of z flags write Y=min(y,N−r), Z=min(z,N−Y).
Then r≤Z. Use the first r prices of B, and the first min(Y,|A|)
of A. This is a legal maximizing choice at r, since the y flags
do not alter Y or Z and each ordinary y position is improved by
either special price. The resulting polynomial is a product of

* N−Y−Z copies of F=1+U+V,
* Y copies of W=1+2U+2V, with each flagged factor replaced by
  1+w(U+V),
* Z copies of H=1+U+2V, with each flagged factor replaced by
  1+U+wV.

The digit identification is exact: degree at most N≤28 makes
i+29j injective and 17^28<2^128 bounds the coefficient sum.

Up to r≤N−y (truncated subtraction), Y and Z are fixed. Increasing
r in that range replaces ordinary H by a better factor. Thus only

    min(|B|,N−y) ≤ r ≤ |B|

is needed. If there is more than one choice then y≥N−1. In this
case all candidates have Y=N−r and Z=r. The original y,z no longer
occur except through the lists and the starting r. Even at r=0
with y>N this gives the correct saturated profile. At most three
products remain and the maximum is still taken per coefficient.
For N=1, y=z=1, ty=0, tz=3 the linear candidates are (2,2) and
(1,8). Their maximum (2,8) does not equal either row. No maximum
after the dot product is justified in this case.

## One triangular table for all unflagged prices

Write ⟨K,P⟩ for the dot with coefficients of P. Define

    A(d,b) = sum_{i=0}^d choose(d,i) K(i,d+b−i)
    B(a,b) = sum_{d=a}^{N−b} choose(N−a−b,d−a) A(d,b)
    C(y,b) = sum_{a=0}^y choose(y,a) B(a,b)
    D(y,z) = sum_{b=0}^z choose(z,b) C(y,b).

Each table has the same triangular index set. Put S=U+V.
Expansion identifies A(d,b) with ⟨K,S^d V^b⟩, then B(a,b)
with ⟨K,S^a V^b F^(N−a−b)⟩ because F=1+S.
From W=F+S and H=F+V the next two transforms give

    C(y,b) = ⟨K,W^y V^b F^(N−y−b)⟩,
    D(y,z) = ⟨K,W^y H^z F^(N−y−z)⟩.

In particular these are ordinary binomial transforms along
diagonals, reversed columns, columns and rows, respectively.
For A, fix d+b and let d vary. For B fix b and reverse d,a at N−b.
The two remaining directions are immediate. If z=0 only the b=0
part is needed in all four steps.

## Removing the extra tag dimensions

An exceptional factor with w=4 or 8 equals
(w−1)W−(w−2)F for y, or (w−1)H−(w−2)F for z. Thus from a price
with one fewer y flag take (w−1) times its value at Y,Z minus
(w−2) times its value at Y−1,Z. For a z flag decrement Z instead.
All remaining flags fit because one was just removed. Induct on the
total number of flags using D as the base. The differences are
nonnegative by the polynomial identity, so natural subtraction
suffices. With interval inputs the subtracted operand must use its
lower bound. Exact integer inputs avoid this issue entirely.

This evaluates every single-candidate case. In the multiple-candidate
case retain the coefficientwise maximum and use the dot with that
one cached vector. This prescription is valid at arbitrary clipping,
including q=k+x. No condition y+z≤N is needed.

## Cost and audit before Lean

[SourceColdTransform2752.py](scripts/SourceColdTransform2752.py)
checks all 6490 cases N≤9, y+z≤9 and legal tags against the
independent cold enumeration and checks every candidate price on
a nonconstant K. Output row digest
b64700ed68ee81def2eeed5bba8b5ece833302add54302dcf5afa1e8e7890641.
Across N≤28 and y+z≤28 there are 136665 one-candidate, 33552
two-candidate and 11700 three-candidate inputs. The last two groups
have just 417 distinct lists of candidate products, with 63284
coefficient positions in their resulting maxima. All can be derived
from factors, with no stored numerator or coefficient data.

For a dense application count take q=6,…,28, x+c≤q, N=q−x−c,
and multiplicity (1+3[x>0]) choose(c+2,2) for tx,k,E,L with
k+E+L=c. This counts 840834 contexts before mode or d-group.
For the d≤1 group even just the unsaturated y+z≤N inputs have
1+8N+16 choose(N,2) tagged profiles. Dotting each with
choose(N+2,2) cells sums to 23779185122 products. The four
transforms sum to 403460112 products by counting 4 choose(N+3,3)
per context. This excludes the tag differences and clipped maxima.
At 332108 packed comparison lanes/s even that scale would take
1215 seconds per mode, with the comparison rate only a proxy.
The four families have 18666064 one-dimensional transforms per
mode, so they must not be implemented with individual scalar
callbacks at all indices. Estimate 25–55 kB additional Lean for
the identities and flag selection, before specializing a packed
evaluator. Further reduction is needed to meet the total budget.
