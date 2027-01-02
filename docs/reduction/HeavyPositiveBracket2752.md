# A nonnegative recurrence for the heavy middle brackets

The current middle book bounds a bracket by an upper cumulative
value minus a lower cumulative value. This works for its directed
rounding. A common upper tariff needs a positive comparison for
the bracket itself. The following recurrence gives that comparison
on the existing physical paths, paying the same unique change.

## Two suffix values at a fixed endpoint

Use `HeavyMiddlePaths2752.Stage`, `Block`, `push`, `pull`, and
`pair`. Fix an endpoint e in the bracket endpoint set D. If it
has a predecessor p, let L_i be the sum of actions at stage i
whose test is at most p, and H_i the sum whose test is above p
and at most e. Let T_i = L_i + H_i. The addition here is
entrywise in both the plain and change matrices.

Use two suffix values, V for all paths at most e and A for the
paths at most e with a test above p. Each value contains both
components of the ordinary middle suffix. Starting from the
original terminal t and zero respectively, pull them backward as

```text
V_i = pull T_i V_(i+1)
A_i = pull L_i A_(i+1) + pull H_i V_(i+1).
```

The bill is `pair s A_0`. To prove the identity, peel the first
stage from the suffix. The stage must be admitted by T_i.
A low label needs a high test in the remaining suffix, and a
high label admits every remaining suffix under e. The fixed
label's contribution is transported by `step`, and summing labels
uses linearity of `pull` in its plain and change matrices. The
empty suffix contributes all of t to V and zero to A. This
induction proves both finite path-sum identities simultaneously.
As e belongs to D and p is its greatest predecessor, the admitted
maximum lies in the bracket exactly when it is at most e and
above p. At the first endpoint, there is no high-test requirement,
and `pair s V_0` is the bracket bill. This also covers the
empty path convention `maximum = 0`.

The two components in each vector preserve the existing single
change semantics. A high test changes which suffix is read.
It does not introduce a second change matrix along a path.

## Upper tariffs and the combined bill

An upper checker can use entrywise upper matrices L' and H'
and upper terminal vectors. Form T' from their sum or use a
separately checked upper for T. Assuming the original matrices,
initial vectors and terminal vectors are nonnegative, the
computed suffixes are nonnegative by induction. At each pull,
use monotonicity in the continuation from `pull_mono` and
monotonicity in the matrix coefficients from the nonnegative
continuation. Pair the result with the original nonnegative start.
Outward rounding of either suffix vector after a pull or after
its sum preserves the bound.

If several endpoint schedules have the same stage actions and
test function, the same argument can track which bracket currently
contains the maximum while scanning a path forward. Assign each
stage label to its first admitting endpoint, and update the peak
index by maximum. The stage can be rejected if it has no admitting
endpoint. At the end, the bucket for e gives exactly the paths
charged to e. For nonempty paths this follows from the fact that
the first admitting endpoint of a maximum is the maximum of the
first admitting endpoints. Seed the empty path in the bucket
for test 0. This permits shared matrix coefficients over several
outputs. The existing `Plans` type allows different schedules
at each e. A common pass needs an explicit map of their labels
to shared test classes and an entrywise comparison on each class.
An entrywise comparison that forgets tests only proves a cumulative
bill and cannot be used to subtract another upper bill.

Connect the new middle bound to the same retained-event cover in
`HeavyMiddlePrice2752.Covers` and the same below/above spill split.
Summing middle and early bounds before the final heavy comparison
lets the ledger use the joint budget without retaining individual
`midPrice` or `firstPrice` pointwise checks. The proposed
21/16 margin for their combined physical bill presumes the
existing sweep, final and pooled caps. Charge the middle spill
once. The outside limit remains 71358/100.

## Pilot work

At a fixed bracket, the two-vector recurrence uses three pulls
per stage, compared with two pulls in the old cumulative pair.
It buys one-sided comparability. Byte or kernel savings require
sharing L/H groups across endpoints or making the upper tariff
materially cheaper to prove. Price the stage matrix entries,
rounding and suffix work under one low endpoint and one large
endpoint. Check that both the First and Middle consumers switch
before crediting any shared S1b dependencies. The paper proves
the positive comparison and leaves the physical tariff and the
numerical budget checks open.
[Combined heavy allowance](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296013112)
