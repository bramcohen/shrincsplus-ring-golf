# RP-2. Locate the exact maximum of a weighted reserve ratio

The recomputation proof needs `max_(0≤x≤y) q(x)/g(x)`
on an integer interval. Here q is quadratic and g is
the installed quadratic reserve factor, positive at every
integer in the interval. A discrete difference gives an
exact test without forming every rational quotient.

## Difference polynomial

Write `q(x)=a+b*x+c*x^2` and `g(x)=A+B*x+C*x^2`.
For `0 ≤ x < y`, the sign of the increase in `q/g`
equals the sign of

```
D(x) = q(x+1)*g(x) − q(x)*g(x+1)
     = (b+c)*A − (B+C)*a
       + (c*B−C*b+2*(c*A−C*a))*x
       + (c*B−C*b)*x^2.
```

To verify the identity, replace `q(x+1)` by
`q(x)+(b+c)+2*c*x` and similarly for g. The common
product and the cubic terms cancel. Positivity of both
denominators permits comparing the numerators with the
same cross product. No assumption on the sign of q or
its coefficients is required.

## Find enough candidates

The adjacent differences of D form a linear sequence.
It either has constant sign or changes sign at most once
over its integer domain. Split `[0,y−1]` into at most two
integer intervals on which D is monotone. An exact split
comes from the sign change of `D(x+1)−D(x)`. Binary search
on each monotone interval locates the runs where D is
negative, zero, or positive, including the boundaries.

Each maximal run of a single sign from edge index l to
r gives a weakly monotone ratio sequence at indices
l through r+1. One endpoint attains its maximum. Thus
compare ratios at the endpoints of these runs together
with 0 and y. Handle y=0 directly. When D vanishes on
all edges the endpoint value suffices. Comparing two
candidate ratios only needs `q(x)*g(w) ≤ q(w)*g(x)`.
After selecting a maximizer, take one quotient, join
with zero, and round upward as required by the field.

The argument also permits a bounded simple scan over
the at most 28 edge signs. Compared with dividing at
every x, this can use the same exact signed arithmetic
and one final division. The sign and boundary searches
must use exact coefficients, since a rounded sign near
an integer extremum could miss the maximizing cell.

The subsequent growth repair and final reserve check
remain necessary. The maximizer here is for the ratio
used to choose the base cell. The vertex supplied to
`Poly.check` minimizes the final reserve quadratic after
all rounding and repair. The two indices solve distinct
inequalities. Kernel reduction and field sizes remain
unmeasured for this construction.
