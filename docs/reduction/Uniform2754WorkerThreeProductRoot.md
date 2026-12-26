# Root and depth-four shares for Product

**Paper proof, unrefereed.** This proves `hfeeAt` in
[CellTableCV2.bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellTableCV2.lean)
and reduces `rootCost` to an expectation on labelled runs. It
also gives the root law used in the
[scalar estimate](Uniform2754WorkerThreeProductScalar.md).
Throughout, take the law with weights `nuWtProd` and score
`ZProd` from [CoreQuotaV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCoreQuotaV2.lean).
These can be supplied to `cellTableV2Le8OfReceipt` or
`cellTableV2Ge9OfReceipt` in
[ProductCellCommonV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommonV2.lean).
The `FromReceipt` specializations fix a different threshold
share k₀/q. The argument here uses the actual depth-four groups.

## 1. Splitting the ordinary amount by site

Let u be 16 or 32, q the load and U the corresponding
[unit cap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29HeavySum.lean). Write a for a uniform bucket
of q labelled tickets. The target cores z consist of one initial
site and 44 directions, hence number u·2^44. Set x=U/(u·2^44).
For a site s write

    X_s(a) = x Σ_(z starting at s) atCore(a,z).

By [rd_ordFeeAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPHfeeExpand.lean)
and [targetMean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsTarget.lean) the ordinary
fee at threshold θ is the uniform bucket mean of
`Moment.fee θ (Σ_s X_s)`. More explicitly,

    atCore(a,z) = G(a,z) ∏_(j=0..10) (F_j(a,z) / N_j),

where G is the fraction of passing target columns, and F_j counts admitted
target words out of N_j in block j. All are nonnegative. The
helper words and columns already belong to a, by
[drawAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsDrawAll.lean).

A group is a common start and four directions. At time t≤4,
before any reduction, the position is 2^t times the initial
site plus the binary value of the first t directions, by
[advance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Population.lean). It is below 16u<2049.
Thus the site determines the entire prefix and no incoming move
from a different parent is possible through time four. Let i_p
count the labels in group p, and let τ be the total number of
groups of size at least two in the bucket. Set

    σ(0)=0,   σ(1)=1/16,   σ(i)=2/i for i≥2,
    χ(τ)=16q/(q+30τ),      S_s=(χ(τ)/q) Σ_(p starting at s) i_p σ(i_p).

These are `sigma0`, `chiQuota` and `prodSiteShare`. If c₁ groups
are singletons then

    Σ_s S_s = (c₁+32τ)/(q+30τ) ≤ 1

because c₁+2τ≤q. In particular S_s is positive exactly when at
least one helper starts at s. If none does, no helper can bid at
date zero. By [emit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsEvents.lean) all events
there are silent, so the first digit test fails for every word
and X_s=0. This zero implication is needed for the score division.

## 2. A law on each root fiber

Index the nonempty root counts by k₀=1,…,q. Let A be the number
of buckets and F the fiber of pairs (s,a) with k₀ labels starting
at s. Every start is uniform and independent by `drawAll`, so

    |F| / A = u binom(q,k₀) (u−1)^(q−k₀) / u^q = wRoot(u,q,k₀−1).

The notation k₀−1 means the corresponding element of `Fin q`.
In particular |F|>0. On `some(s,a)` for (s,a)∈F put weight
S_s(a)/|F| and score X_s(a)/S_s(a). Off F the weight is zero.
Put the remaining weight at `none` with score zero. This is a
law since each S_s≤1. The score `ZProd` is nonnegative on the
entire carrier, including its zero-share branch.

Write f(θ,z)=`Moment.fee θ z`. For every θ≥0 the expectation
`fee1` under this law is exactly

    E_F[f(θ S_s, X_s)]                                               (1)

by positive homogeneity and f(θ,0)=0. Here E_F is uniform on the
fiber. By [fee_share_scaled](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPFeeShare.lean)
the fee before splitting is at most Σ_s S_s f(θ,X_s/S_s).
Sum over buckets and group by k₀. Zero root counts contribute
zero, and the result is

    rd k i (ordFeeAt θ) ≤ Σ_(k₀=1..q) wRoot(u,q,k₀−1) · fee1(ν,Z,θ),

where k is the width index, i=q−1 and ν,Z use the indicated
fiber. This is `hfeeAt`. At θ=0 it is an equality since the fee
is linear there. The same splitting calculation holds for
(z−θ)₊, by subadditivity at summed thresholds and monotonicity
in θ.

## 3. Route shares within the site

A route is full when its helper count is positive at all times
0,…,44. Write i₄ for the size of its group at time four, k_end
for its count at 44 and A for the sum of `added` at the 44
parents on the route. Assign the route the share

    π_z = [full] k_end 2^(−A) σ(i₄) χ(τ)/q.

We claim that Σ_(z starting at s) π_z ≤ S_s. Fix the prefix
through time four. On a full route,
[exactCredit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Population.lean) for the time-four
cursor and the last 40 directions gives k_end 2^(−A), since all
four initial increments vanish. All credits are nonnegative and
[creditSum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Tree.lean) bounds their sum by i₄. This
applies even when later paths meet. Multiplying by the common
factor σ(i₄) χ(τ)/q and adding over these prefixes proves the
claim.

For a fixed label and date, `Tapes.incoming` is one precisely
for a noncenter whose **chosen** child is either target child.
These are `enter` and `visit`. A `send` uses the opposite child
and contributes zero. Equivalently, combine `Tapes.increments`
with [blockLabels](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Contacts.lean),
[eventUsed and eventExtra](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean).
Thus a block with m activations of which s′ are sends contributes
exactly m−s′ to A. This is the exponent in
`suffixEntries` at block zero.

Since θ Σπ_z≤θ S_s, subadditivity at summed thresholds and
homogeneity give

    f(θ S_s, X_s) ≤ x Σ_(z starting at s) f(θ π_z/x, atCore(a,z)).    (2)

This form accommodates routes with zero share and positive
score. They pay the full linear amount. Both inequalities follow
also by writing the fee as the maximum of vz−θv² over 0≤v≤1,
using the same v for the unsplit sum.

## 4. Matching the lanes

Let B=39/50 be [Moment.width](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/MomentGrid.lean) and let U₁₆
denote U at u=16. In [ProductCellCommon](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommon.lean)
the parameter t₁₆ is B for u=16 and (82/149)B for u=32. The ratio
of the two [slot rates](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Distinct.lean) is 820/745.
Consequently

    t₁₆ u/U = 16 B/U₁₆.

For lane r=1,…,48 take θ=t₁₆ 2^(r−16). Then the threshold in
(2) is

    [full] laneTheta(q,k_end,r) 2^(−A) σ(i₄) χ(τ),
    laneTheta(q,k_end,r) = (16·2^44 B/U₁₆) (k_end/q) 2^(r−16).

For lane zero take θ=0 and `laneTheta` zero. These are precisely
[blockThetaV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefsV2.lean) at j=0 and
[laneTheta](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefs.lean). The site's
S_s has already been used once in (1). There is no further
division by S_s in this threshold.

Uniformly average over F. Conditional on the site and the set of
labels starting there, the core of each such label has its 44
independent directions, each other label has a uniform off-site
start and its 44 directions, and all these choices are independent.
The unused ticket factors disappear. The independent strip and
column averages from `drawAll` are exactly the remaining averages
in `suffixScoreAtV2`. Averaging the 2^44 target directions in
(2) leaves the multiplier x 2^44=U/u.

Let D(k₀,r) be any uniform upper bound for the expectation, over
this conditional helper law, of the fee of `atCore` with the
just-displayed threshold, for a fixed target and fixed set of
k₀ root labels. Then

    fee1(ν,Z,Th(t₁₆,r)) ≤ (U/u) D(k₀,r).                           (3)

For k₀≥9 the linear bound T_0(k₀) of
[Product scalar §3](Uniform2754WorkerThreeProductScalar.md#3-terminal-value-and-backward-induction)
suffices at all lanes. In particular at lane zero this gives

    ν.ev Z ≤ (U/u) T_0(k₀) = U · scalar0(k₀)/(u · 2^244).

This is exactly `ScalarRootBound` with `LRootGe9`, since
`ν.ev Z` is the fee at zero. For 1≤k₀≤8 it suffices to justify the
following choice of upper bound with ρ=40/39 and C=`CstPhysV2` for the cell's
exact offers.

    D(k₀,r) = C(0,(k₀,0,0,0,0),r) / (ρ^(q−k₀) 2^172).             (4)

Indeed the factor in (3) then gives precisely U times `scRoot`
times C on `rsRoot`. This identifies the remaining comparison
for `rootCost` on the chosen law. It does not assert that a
rounded receipt by itself gives (4).

## 5. Units in the two published grids

Here are the factors needed to use (3) at the advertised fee
threshold. At width 16 use lane 16. At width 32 use weights
15/82 and 67/82 on lanes 16 and 17. Their mean threshold is
B because (15+2·67)/82=149/82. The fee is convex in threshold
so this mixture gives an upper bound. Lane zero gives the mean.

The [pinned generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidatePinnedBounds.py)
uses U′=(5713/4002)U and B′=(5713/4002)B=2561/2300. Thus the
normalized thresholds are unchanged. The
[excess calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProduct.py) uses
C=(2^59+131)/(131·2^52) with U′, and the positive part. Its
threshold at width 16 is C, with (82/149)C for width 32 at
lane 16. Equations (1)–(3) and the threshold interpolation hold
with those substitutions. The two terminal tests must be
evaluated separately.

One can check the fee normalization using the constants of
[Short2755](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Short2755.lean), [Windows93](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Windows93.lean)
and [Load.scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Heavy.lean). The reduced numerator
and denominator are `guardBase1Num` and `guardBase1Den` in
ProductCellCommon.

```python
from fractions import Fraction as Q

z = (4992 * 2160 << 18) - (36*614407 + 512*36*82 + 512*4992*6*2)
assert z == 2826571050756
a = (1 << 81) * 39 * 135 * 255**15 * ((1 << 62) // 255**6)
assert a == (1 << 70) * 4992 * 2160 * 255**15 * ((1 << 62) // 255**6)
u16 = Q(a*4002*745, 2**129*29*z)
v16 = Q(a*5713*745, 2**129*29*z)
base = Q(39, 50)*2**32/u16
assert base == Q(2561, 2300)*2**32/v16
assert base == Q(94919853450949469481625805385629696,
                 405275252185966718763363994010379581451416015625)
assert Q(82, 149)*32*745 == 16*820
```
