# Collecting the oldest count before reading arrival digits

## Approach

Use the grouping of [RetainWalkGroups2752](RetainWalkGroups2752.md)
one step earlier on ordinary inputs. Fix the incoming bit, k, x, tx,
y, ty and let n = q−k−x and N = n−y. Sum over the oldest count z
and its tag before extracting any digit. This is the ordinary
counterpart of the fresh aggregation in
[ArrShare](../../src/Uniform2754ChainRadiusProofJointShiftArrShare.lean).
The oldest factors need only a quadratic in the early variable
with three univariate coefficients in the sum of both variables.

## Estimate

For the dense arrays of the [Walk bill](Uniform2754WorkerThreeWalkBill2752.md)
§5 the following counts apply per step and width. Count all tags at
positive size, only zero at size zero and both incoming bits. At
fixed k,x,y multiply the number of choices by (n+1)(n+2)/2 for
the digit positions. Before collecting, multiply also by 1+4N.
The check in scripts/RetainOrdinaryGate2752.py uses these formulas.

| q | Windows | Groups | Digits before | Digits after |
|---:|---:|---:|---:|---:|
| 6 | 8358 | 1470 | 120120 | 16296 |
| 12 | 120874 | 10426 | 5074342 | 332878 |
| 14 | 220950 | 16270 | 12015600 | 671568 |
| 20 | 898842 | 45962 | 90947934 | 3517206 |
| 28 | 3400714 | 123482 | 632480662 | 17327326 |

These count reads in a dense traversal. The actual support may
be smaller and merged digits require a wider radix.

## Algebra

At arbitrary natural early and late arguments E,L set T = E+L,
s = den(u,b)/4096, P = 1+2sT and B = 1+num(u,b)T. The oldest
factor of weight c is P+2(c−1)sE. In particular weight two
adds 2sE and weight four adds 6sE. The tag-three rule changes the
weight-two factor to the unit-weight factor P. Write w₀ through
w₃ for the four masses at z, taking missing inputs as zero.

For z = 0 only w₀ contributes. For z > 0 the sum of the four
weighted palettes is

    a(z) P^z + E b(z) P^(z−1) + E² c(z) P^(z−2)
    a(z) = w₀+w₁+w₂+w₃
    b(z) = 2s(w₁ + (if z=1 then 3 else 4) w₂ + 3w₃)
    c(z) = if z≥2 then 12s² w₂ else 0.

Indeed tag one upgrades one factor to weight two. Tags two
and three both upgrade one to weight four. Only tag two with
z≥2 also upgrades a second factor to weight two. Multiplying
the two increments gives the quadratic term. Take b(0)=c(0)=0
and use natural subtraction throughout.

For a list f indexed from 0 to D define

    H(D,f) = ∑_{i=0}^D f(i) P^i B^(D−i).

The sum over the oldest count with spare factors included equals

    H(N,a) + E H(N−1,b(·+1)) + E² H(N−2,c(·+2)),

omitting terms whose shift exceeds N. This follows by substituting
i=z, z−1, z−2 respectively. Peel off i=0 for the recurrence

    H(0,f) = f(0)
    H(D+1,f) = f(0) B^(D+1) + P H(D,f(·+1)).

Multiply once by the shared age-two palette. The result equals
the sum of mass times blockMass for every E,L. The polynomial has
degree at most n, with nonnegative coefficients. Choose radix one
greater than its value at (1,1), or any larger integer at least two.
For zero total use radix two as well. Evaluating at E=R and L=R^(q+1)
separates all exponents since the early degree is at most q.
Every coefficient is less than R. Thus the digit at e+(q+1)l
is exactly the weighted sum of incoming digits. The remaining
count min(y,n−e−l) and tag reset are independent of z and its tag.
Multiplication by the subsequent rank price distributes over
this sum. Invalid windows can retain their original evaluation.

## Lean cost

Use a symbolic palette identity by the three cases z=0, z=1 and
z≥2. Prove the spare-factor recurrence separately by induction,
then the shifted sum identity by peeling the first two entries.
The identities apply to arbitrary natural arguments and weights.
No evaluation of a concrete window array is required in these
proofs. The digit argument needs the grouped radix, never the
original per-state 590-bit bound on the merged mass.

The equivalent reverse traversal uses H(D+1,f) = B H(D,f) +
f(D+1) P^(D+1), by taking out the last entry. In this direction
the proof of the shifted sum identity extends all three partial
sums together. At each positive step multiply the old sum by B and
add exactly the new palette row. At N=1 there is no quadratic row.
At N=2 the first quadratic row has exponent zero. These two cases
initialize the induction for N≥2.

For Lean use the weighted sum of arrivalPoly as a single polynomial
in the radix. Evaluate using arrivalEval and the identity for
combined. Apply readEval once using the evaluation at one, then
distribute the coefficient through the two finite sums and use
arrivalRead for each original window. This argument uses one
symbolic polynomial, two finite-sum identities and no reduction
of powers at a particular load.

## Substitution in the column evaluator

For any test function on columns, expanding a column list gives
two finite sums, first over total arrivals and then over early
arrivals. A summand is the corresponding arrival digit times the
test function on the normalized key. The admissibility test uses
only k, x and total arrivals. The key uses neither z nor tz.
Consequently these two sums distribute over any finite weighted
sum of digit vectors at the same young state. Apply this identity
first over z and then over tz. Substitute the grouped read theorem
for the digit vector. The result agrees with the weighted sum of
all original regularColumns lists, even if the summed digit is
larger than the bound for an individual input. This proof needs
two interchanges of finite sums and no concrete state enumeration.

Finally specialize to perColumn. For k+x+y≤q and z≤N each input
satisfies inRange, so regularRest is empty. The original regular_value
identity converts each summand to ordinaryPrice. Thus one grouped
evaluation suffices for that entire family of ordinary states and
an arbitrary continuation. This uses one symbolic inRange check,
independent of the number of entries.

## Connecting the full sweep

Take the existing bundle operation with key the incoming bit and the
state after replacing z,tz by zero. Use 4z+tz as the vector index,
with 4(N+1) entries, at most 116 for a feasible load. Index zero
has one meaningful tag and the next three entries get zero price.
For a family vector V set w(z,t)=V(4z+t). Use the bit length of
combined at (1,1), with at least one bit, as the digit width. This
gives at most one evaluation at (1,1) and one at the selected radix
per group. Extract using a shift and remainder. For any column test
function, ordinary_columns gives the sum of the weighted original
column evaluations. Splitting the vector dot into blocks of four
gives exactly this sum with three zero terms. The vector length is
a multiple of four, so the split follows by induction adding the
last four positions. Use the existing bundle identity. Only valid
states with tag below four and zero tag at zero size use a vector.
Every other input passes through regularGood, and regularRest is
unchanged on the whole batch. Each valid index decodes by quotient
and remainder by four and gives the original state. This proves
equality against every column test without any assumption on the
batch or on collisions in the sorting key.

Apply render_eq to this column equality, appending the same fresh
columns on both sides, and retain the packed rank evaluator by its
render identity. Induct on the number of forward steps with the
ordinary price as next continuation. This preserves final mass
against every continuation. The initial contribution is unchanged.
In particular the grouped final calculation has the same numerical
threshold as replayScore. These substitutions are symbolic. No
sweep is reduced during kernel checking.
