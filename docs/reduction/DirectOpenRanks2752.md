# Direct paired ranks by unrestricted counts

Use k incoming centers, n new positions of which t are late, c=k+n
and survivor index j. This is the empty-mask paired book of the
direct prefix at stages 2 through 6. The first book, the nonempty
mask at seven and the rear at eight remain unchanged. The following
works on both flag coordinates, including the phase difference.

## Monotonicity before rounding

Fix an original target word. For a subset S of the four tested
positions put x_i=1 when i is outside S and zero otherwise.
A projected digit is the maximal threshold 9 when x_i=1, and
the target digit otherwise. A cumulative count in
[SixRank](scripts/Uniform2754WorkerThreeSixRank.py) is a polynomial
in x with nonnegative coefficients. Indeed a candidate word
contributes its multiplicity times the product of x_i over the
tested positions failing the strict comparison. The open test
itself is x_i. This remains true if only an interval of positions
is compared.

Write C for the center, A for the sum of four offers and B for
the last two, each a polynomial also in survivor variable J.
Use subscript 0 for phase zero (thin) and 2 for phase two (full).
By offered, each full slot equals its thin slot plus 32 times
one cumulative count. Each thin slot and C use only positive
multiples of the above tests and counts. In coefficient order,

    A₂ ≥ A₀,  B₂ ≥ B₀,  A₂−B₂ ≥ A₀−B₀ ≥ 0.

The two positive polynomials are therefore

    P = C^k A₀^(n−t) B₀^t
    Q = C^k (A₂^(n−t) B₂^t − A₀^(n−t) B₀^t).

Both decrease coefficientwise when t increases. For t<n,
subtract the next term. The first difference contains
A₀^(n−t−1) B₀^t (A₀−B₀). The second difference is the
corresponding full product less the thin product. All three
factors increase from thin to full, proving the assertion.

A monomial in x survives the alternating sum over S precisely
when its support contains all four positions. In fact its
contribution is the sum of (−1)^|S| over subsets of the
complement of its support. Thus the empty-mask read preserves
these inequalities and is bounded above by evaluation at x=1
in all coordinates. Sum over target multiplicities afterwards.
This proof requires **both** the difference between phases and
the mask inversion to precede ceiling. It does not subtract
upper bounds for the two phases.

## Explicit common columns

At the open threshold divide C and all offers by the radix 1445.
The center becomes 15+J. For thin slot i the survivor coefficient
is 2·2^i and the constant is 32−2·2^i. Each full constant adds 32.
Consequently the open rows are computed using

    C = 15+J
    A₀ = 98+30J       B₀ = 40+24J
    A₂ = 226+30J      B₂ = 104+24J.

Use the same P and Q formulas with these normalized polynomials.
The target multiplicities sum to one radix. Together with the
c factors this cancels the entire radix power in the denominator.
Divide the coefficient at j by 16^c 4096^n, with an additional
two for Q. Set the true flag to zero at j=c as in sliceTick.
At shift 32+8n the effective upward division exponent for P
is 4c+4n−32 and for Q one more. Negative exponents are exact
left shifts. These dominate the original rounded lanes and hence
the native shift-500 fractions. At c≤28 the open coefficient sums
are at most 256^28 < 2^256, so the four linear forms can be
powered and multiplied at J=2^256. No interdigit borrow occurs
in forming Q.

For a cutoff h and late cap T use the original paired rows when
n<h. Otherwise replace t by min(t,T) in the open formulas.
The monotonicity proof also permits capping t in a region still
computed by signed inversion. The replay below changes only
the open region. Every prefix step is positive in both lanes,
and all remaining upper computations in
[DirectGroupedTransfer](DirectGroupedTransfer2752.md) are monotone.
Keep the destination marks distinct when multiplying by the rows.

## Projected application

In H of SourceDirectTransform2752 at 16e20263b, for each n form

    H_n(V) = [X^n] H(X,X,V).

For n≥h retain the separate coefficients [E^(n−t) L^t]H for
t<T. For the capped row take H_n minus their sum, exactly the
sum for t≥T. This subtraction on naturals is exact by the
disjoint coefficient partition. The t<T terms can be generated
by truncating L at T throughout the substitution. At T=0 the
diagonal substitution alone suffices in the broad region. All
terms have the same c=k+n, thus the same outgoing residual
degree and the same two next marks at fixed j and flag. In
particular the projection and its upward rounding argument
remain valid. At block two use the original age-two transition
with the modified rank only.

For an upper count of products per projected stage and flag,
sum over q=3..28, x+c≤q and n≤min(25,c), multiplying by
1+[x>0]. Count n+1 below h and min(n,T)+1 otherwise.
For h=6,T=0 this gives 154155 versus 438138, before assembly
of H. Distinct (c,n,t) rows across all loads decrease from
4329 to 809. This comparison excludes the unchanged first
and terminal computations.

## Verification

The [driver](scripts/DirectOpenRanks2752.py) builds the full
rank tables, checks both coordinate inequalities and the
monotonicity of native replay and open rows at all 4329 triples,
94185 survivor cells. The check uses the common coarser grid.
The argument above supplies the comparison before rounding.

For a second cutoff C use the open replacement only if both
n≥h and c≥C. The load-22 baseline is 87257178 millionths of
one μG. The table reports ceilings in the same units.

| h | T | C | upper | increase |
|---:|---:|---:|---:|---:|
| 5 | 25 | 0 | 87373971 | 116793 |
| 5 | 0 | 0 | 87396357 | 139179 |
| 4 | 25 | 0 | 92481622 | 5224444 |
| 6 | 0 | 0 | 87259596 | 2418 |
| 0 | 25 | 8 | 87257192 | 14 |
| 7 | 0 | 0 | 87257211 | 33 |

The third row would alone exceed the shared slack at unchanged
other prices. The fourth is a candidate for a full replay.
Reproduce the check and these six trials with

    python3 -I -B docs/reduction/scripts/DirectOpenRanks2752.py --load 22 5,25,0 5,0,0 4,25,0 6,0,0 0,25,8 7,0,0

SHA-256 of the check line and six result lines, with LF,
is `f7bbead17c3748cd2f535794a897caac5e25ec893f012b532e47cf93c95e89ab`.
The experiment reused intermediate tables across runs and
checked equality of the modified rank inputs for all six trials.
These are paper bounds and integer tests. They leave the
remaining loads and kernel resource estimates open.
