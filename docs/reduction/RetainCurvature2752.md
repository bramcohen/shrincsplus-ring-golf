# Low retained sums with one-sided second differences

This gives alternatives to Cedar's constant ceilings (#629, 8296368845).
All prices here are in μG. Write p(n) for pairTicks[n−1] divided by
10^6 in Uniform2752RetainAssembly, 3 ≤ n ≤ 28. Take an arbitrary
rational sequence y on these loads dominating commonPairRow at
t.val = n−1. It may be a smoothed upper bound. It need not equal p.

## Three blocks

For each row require y(i) ≤ p(i) and y(j) ≤ p(j). With
δ(t) = y(t+2) − 2 y(t+1) + y(t), require δ(t) ≤ B only at
the positive coefficients listed in order from t = l through r−2.

| l..r | i,j | w,z | B | coefficients |
|---|---|---|---:|---|
| 3..16 | 5,12 | 5,9 | 4 | 1,3,1,0,0,1,3,6,10,6,3,1 |
| 17..24 | 19,23 | 5,3 | 5 | 1,3,1,0,0,1 |
| 25..28 | 26,28 | 3,1 | 18 | 1,0 |

These hypotheses imply

    ∑ y(n) ≤ 1119.172215
    F ≤ 1119.172215 + 117.578906 = 1236.751121.

For a proof, the functional A(f) = ∑[l..r] f − w f(i) − z f(j)
vanishes on constants and on the identity by the two moment checks
w+z = r−l+1 and 2(wi+zj) = (l+r)(r−l+1). Telescoping twice gives

    y(x) = y(l) + (x−l)(y(l+1)−y(l)) + ∑[l..r−2] δ(t) (x−t−1)₊.

Indeed the forward difference of the ramp at x is one exactly
when x ≥ t+1. Applying A leaves coefficients

    c(t) = (r−t)(r−t−1)/2 − w(i−t−1)₊ − z(j−t−1)₊.

They are the displayed nonnegative integers. Thus each block costs
at most w p(i) + z p(j) + B ∑ c(t), with coefficient sums 35,6,1.
A supplier may instead prove the weighted residual bound directly.

Use zRow_le_commonPairRow at the paid loads and the zero account
rate at the other two as in directOfPairRows. Exchange the sums to
bound directPrice. Apply retain_natural with the stated terminal
cap, leaving its 0.123 adjustment separate. At J = 4271/2, the
unchanged balance permits L ≤ 1339.248879. A four-block variant in
the script gives F ≤ 1156.468147 and L ≤ 1419.531853.

## Alternatives with pointwise hypotheses

Another supplier can prove y(n) ≤ Q(n) on each block directly.
Take Q to interpolate p at the indicated loads, of degree at most
one or two respectively. Each Q dominates the published ceilings
at every integer in its own block by exact evaluation.

| Degree | Blocks with interpolation nodes | F including terminal |
|---|---|---:|
| 1 | 3..10 (3,10), 11..20 (11,16), 21..28 (22,27) | 1209.143954 |
| 2 | 3..12 (5,6,12), 13..28 (13,20,28) | 1221.300677 |

Run python3 -I -B docs/reduction/scripts/RetainCurvature2752.py.
It enumerates interpolants, partitions contiguous loads and verifies
the curvature identities on p. All choices here fit L = 1326
conditional on the tight joint and terminal inputs.

## What still costs work

The six anchors alone do not imply the result. Even pointwise
domination by p does not transfer its curvature bounds. For example
(1,0,1) ≤ (1,1,1) has second difference 2 instead of 0.
The curvature route needs a proved upper sequence with controlled
differences. The interpolation route needs coverage over whole
blocks. Reusing all 26 original comparisons would certify the
numerics while saving no provider work. The arithmetic adds a
constant number of short sums. Kernel cost of coverage is open.
Credit zero incremental bytes over the existing low retain proposal.
