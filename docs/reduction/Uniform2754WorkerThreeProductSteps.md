# From labelled runs to the Product cells

**Paper proof, unrefereed.** Here is the remaining comparison
(4) in [Product root](Uniform2754WorkerThreeProductRoot.md).
The result applies to the 40 Product cells, with the **full**
radii of [Product scalar](Uniform2754WorkerThreeProductScalar.md),
the quota of [Product pairs](Uniform2754WorkerThreeProductPairs.md)
and the detailed rows specified below. It proves `rootCost`
against `CstPhysV2`. Replacing the terminal supremum by the
computed guard is a second step and requires the common prefix
condition in [Quiet helpers](Uniform2754WorkerThreeQuiet.md).
Checking a particular array of stored upper bounds is separate.

## 1. The quantity to be bounded

Use u=16 with 6≤q≤27 or u=32 with 9≤q≤26. Take q labelled
helpers, a fixed target core and a fixed set of k₀ labels
starting at its site, where 1≤k₀≤min(q,8).
Give the other labels independent uniform starts off that site.
Take all helper directions, block words and columns with their
usual independent laws. The four digits **within** a word have
their joint distribution. This factorization is the one in
[drawAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsDrawAll.lean).

Use d=39/40, ρ=1/d and p_j=40+12(11−j). For the exact offers O
of [ProductCellCommonV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommonV2.lean)
normalize the [physical page](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefsV2.lean) by

    V_j(S,r) = CstPhysV2(width index,q,O,j,S,r) / 2^p_j.

For each input lane r=0,…,48, let B_r be `laneTheta(q,k_end,r)`
at the terminal number k_end of centers. Write G for the fraction
of passing target columns and P_j=F_j/N_j for the fraction of
admitted target words in block j. On a given route let A count
entries, i₄ count centers at time four, and τ count depth-four
groups of size at least two, as in Product root. Write f(θ,z)
for `Moment.fee θ z`. We prove

    E f([full] B_r 2^(−A) σ(i₄) χ(τ), G ∏_j P_j)
      ≤ d^(q−k₀) V_0((k₀,0,0,0,0),r).                              (1)

Here σ(0)=0, σ(1)=1/16, σ(i)=2/i for i≥2 and χ(a)=16q/(q+30a).
The indicator requires a center at every time from 0 to 44.
It includes the endpoints. With the factor U/u from Product
root, (1) gives `rootCost` for the law `nuWtProd,ZProd`.

## 2. Partition before taking any maxima

For each label partition its cores by the sequence of its four-slot
[runs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean). Use ordinary `.plain` choices
throughout. The record through any number of blocks fixes the
events of each label, the center counts at all intervening dates,
its statuses and the prices of the runs already chosen. For fixed
helper words the counts F_j on those blocks are then fixed by
[frameValue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean). In particular
this partition never uses the helper words or columns.

At a block start use [the five counts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryCounts.lean)
S=(k,x,y,h,w) for centers, blocked for one or two further blocks,
fresh and older respectively. The other labels are free. Put
n=q−k−x−y−h, counting free **and** older. Take t activations from
those n labels and l from the h fresh ones. Set m=t+l. An
activation is a join, visit or send. A selection is retained if

    k+m ≤ 8,       m ≤ 4,       k+x+y+h+t ≤ 9.                     (2)

Write a and b for the counts of long and short exits respectively.
Set i=k+m−a−b. The successor state is

    (i,y+b,a,x,h−l).                                               (3)

In particular the sum of its five counts is k+x+y+h+t.
The initial state is (k₀,0,0,0,0). There is no fresh or older
label through entry to block 1 and no older label through entry
to block 2. If a block has e sends, its contribution to A is
m−e by [Product root §3](Uniform2754WorkerThreeProductRoot.md#3-route-shares-within-the-site).

Separate the full list of records into the following disjoint cases.

**All selections retained.** Fix the complete labelled record R.
Let W be the product of [run prices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryProfile.lean)
and c the number of outside labels that stay dark throughout.
Apply [Product pairs (3)](Uniform2754WorkerThreeProductPairs.md#4-paying-the-second-threshold-factor)
with fixed words and columns, amount multiplier ∏P_j and threshold
multiplier [full] B_r 2^(−A) σ(i₄). All of these are fixed on R.
The result, including the dyadic split of χ there, is at most

    W d^c Σ_(v=0..3) Q_v L_R(G ↦ f([full] B_r 2^(v−A) σ(i₄), G ∏P_j)).

Here L_R is **one** nonnegative terminal measure for the record.
Q is the probability vector `quota(q,u,min(q,q−n+w+t))` with the
actual counts and selections of block 3. Use it at that block.
Every outside label except the c quiet ones has activated at
least once, so d^c≤d^(q−k₀) ∏ρ^m over the eleven blocks. Thus
each retained step can carry its run prices times ρ^m, with
the initial d^(q−k₀) outside the calculation.

**First failed selection in block j.** Fix the preceding labelled
record. The remaining sets are a product, with the original
root normalizations multiplied by the preceding run prices.
This follows one block at a time by
[update](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryTransfer.lean) on the
restricted sets. Write W_pre for the product of preceding
prices. To use the new denominators inside the integral,
multiply the result outside by W_pre. Drop the threshold and
apply [Product scalar (5)](Uniform2754WorkerThreeProductScalar.md#4-first-discard)
to all failing selections from the given prefix. Their charge is
at most

    d^(q−k₀) W_pre (∏_(b<j) ρ^m_b P_b) J_j(S),

where J_j is the first-discard payment there. Indeed its ρ^n
covers every outstanding discount on the actual prefix. No
refund for the failing selection is used. Nor is the quota
estimate on completed records applied to this case.

Consequently we can add both cases on the same tree. A failure
is a leaf of value J_j(S) independent of lane. Every retained step
above it still multiplies the linear amount by P_b. Inserting a
probability mixture for σ or χ along such a prefix leaves that
amount unchanged. In particular at block 3 the same Q can be used
on every retained selection, independently of whether a later
block fails. Until now nothing has been interpolated in w.

## 3. Splitting a fee into lane reads

The fee is nonnegative, positively homogeneous, decreasing in
threshold and convex in each argument. These facts follow by
maximizing vz−v²θ over 0≤v≤1. We apply convexity to this function
**before** substituting any rounded table.

At fixed words let P=F/N in one block. If F=0 the term vanishes.
Otherwise choose j′ with 2^(−j′−1)≤P≤2^(−j′). Since N≤2025
we may take 0≤j′≤10, including P=1. For the upper endpoint use
probability 2^(j′+1)P−1 and for the lower the remaining probability.
Given remaining amount z, convexity in P and

    f(θ,2^(−b) z) = 2^(−b) f(2^b θ,z)

give two nonnegative weights. In units of 1/(2048N) they are

    H_(j′)   = 4096 F − (2048 N)/2^j′,
    H_(j′+1) = 2048 F − H_(j′),                                    (4)

all other H_b being zero. Thus their sum as rational weights
is P, just what is required above a failure leaf. This formula
is integral and gives the same weights at a common endpoint.

For a full route split σ at block 0 by its own mean between
adjacent powers of two. At i₄=1 take shift −4 exactly. For
2≤i₄≤8 use 2^s≤2/i₄≤2^(s+1) with probability (2/i₄)2^(−s)−1
on the upper power. At 2/i₄=1 just use shift zero. Set s=0
in subsequent blocks. Denote the actual shift of this mixture
by s′, and the block-3 quota shift by v, zero elsewhere.
After (4) the combined shift in the block is

    b + e − m + s′ + v.                                           (5)

The sign of e is positive since sends cost no entry. The partial
sums of (5) need not stay in range. For r>0 the stored operation
[cl](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductStore.lean) adds (5) and
clips to [0,48]. Lane zero is absorbing and represents threshold
zero. At the upper boundary the clipped threshold is at most the
intended threshold. At a nonpositive index it becomes zero.
All later multipliers are nonnegative, so the resulting terminal
threshold remains a lower bound. If a block lacks a center at
any of its five boundary times use lane zero for its successor
regardless of (5). This gives exactly the linear test on nonfull
routes, including a loss of the center followed by reentry.
When i₄=0 no σ split is needed.

After all splits, average over the columns. For every retained
record, the terminal expression at resulting lane r′ is

    E_columns L_R(G ↦ f(laneTheta(q,k_end,r′),G)) ≤ V_11(S_end,r′).

Indeed the witness from Product pairs occurs in the supremum
for `rawCstPhysV2`. It uses only history and quiet modes and its
state and k_end agree with the record. At 11 the remaining rank
product is one and `fullFrom` just tests k_end>0. The comparison
is also valid for the strengthened pinned mode since this witness
does not use that mode.

We now have a sum over a finite tree with nonnegative factors,
a lane at each node, terminal functions V_11 and earlier constant
payments J. Each node depends on its past and its current words.
It has no dependence on future words. This is the point at which
we may evaluate backward. We shall bound each sum below a fixed
prefix uniformly in its labelled histories, keeping only the
five counts and the input lane.

## 4. Selection weights

Fix a labelled prefix. At each center use the price of an
initial streak, at a dark run the price one and at an activation
the reference rate 1/4096 times the copy factor. The detailed
rows below include these prices. The remaining rate multipliers
satisfy [envelopeBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryEnvelope.lean).

* For free labels use R=4096·`startRate u j` of
  [Product scalar §2](Uniform2754WorkerThreeProductScalar.md#2-one-linear-row),
  and restrict to the eligible slots in its table. Blocked
  labels stay dark.
* For older labels use at most two, or mark one with the
  profile (2,1,1,1) by activation slot.
* For fresh labels use at most four, or mark one with one
  profile (4,2,1,1), (0,4,2,1), (0,0,4,2) or (0,0,0,4). The
  peak for a fixed label is chosen once from the previous
  history, before summing its alternative runs.

As in Product scalar let Z_t be the coefficient of z^t in

    (1+Rz)^(n−w) (1+2z)^w.

In an ordinary row every activated label uses the reference
rate. A marked row multiplies that rate for one distinguished
activation by its profile entry. For retained selections use
these weights, before interpolation or quota splitting.

| Selection | Row | Weight |
|---|---|---:|
| t=1, l=0, free | 0 ordinary | (n−w) R ρ |
| t=1, l=0, older | 1 marked older | w R ρ |
| l=0, t≠1 | 0 ordinary | Z_t ρ^m |
| l=1 | 2 marked fresh | Z_t h ρ^m |
| l≥2 | 0 ordinary | Z_t binom(h,l) 4^l ρ^m |

To verify the table, consider a fixed subset of activated labels
and apply a uniform successor bound for each exit and lane. The
word and run sum is invariant under relabelling within each
role. Any restrictions from the prefix can be dropped by adding
nonnegative terms. Choosing t labels among the n then gives Z_t
by expansion, and selecting l fresh ones gives binom(h,l).
The marked older case uses R≥1 whenever w>0. For a single fresh
label the row must bound every possible peak, handled in §6.
The factor ρ^m occurs even on repeated activations. No count
in (2), (3) or Q changes when a role is marked.

## 5. Counting the detailed rows

A row is indexed by shape, role, k,m and exit counts a,b.
Use shapes 0 at block 0, 1 or 2 at block 1 for widths 16 and
32, 4 at blocks 2–7 and 5 at blocks 8–10. Shape 3 is included
only to compare the complete generator. Use N and eligible
slots from the shape. Give each of the k+m labelled helpers
an independent **whole** word from the corresponding
[alphabet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Alphabet.lean), including multiplicities.
For the moment fix a profile wherever required.

Separate out the outcomes missing a center somewhere in this
block, called flat. Sum their weights with all bins combined.
For the remaining outcomes keep the bin β from (4) increased
by one for each send. Since m≤4, the resulting β≤15. Keep the
lists in the order flat, then β=0,…,15. The common denominator is

    D = 2048 N (16N)^k (32768N)^m.                                 (6)

Here are details of the integer calculation. For each slot d let
T_d be one plus the largest digit. By
[offerAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Synthetic.lean) a helper offers zero when
silent, one plus its digit on a tested date, and full coverage
on a departure or visit. Use T_d for full coverage. For the
coordinate maximum y of offers, F(y) counts words whose digits
are strictly below y in all four positions. For x in the box
0≤x_d≤T_d, form the polynomial

    H(x) = Σ_b H_b(F(x)) z^b.

Extend by zero beyond the box. Write Δ_d H(x)=H(x)−H(x+e_d),
where e_d is a coordinate unit vector. Then

    H(y) = Σ_(x≥y) Δ_0 Δ_1 Δ_2 Δ_3 H(x).                           (7)

This follows by four telescoping sums. In the summand at x each
helper has only to respect the coordinate bounds x, independently
of every other helper.

For a fixed x write C(l,r) for the number of whole words below
the corresponding bounds on [l,r), so C(l,l)=N. A streak begins
at l, follows up to r and departs at r<4 or survives at r=4.
By [Run.atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean) the integer factors are

    departure       2^(3+l−r) C(l,r) [x_r=T_r],
    survival        2^l C(l,4).

Use l=0 at a center. At each eligible activation slot t, sum
three possibilities with the entrant denominator of (6).

* A join takes half the above streak factor at l=t+1.
* A visit gives 8N [x_t=T_t].
* A send gives 8 C(t,t+1) z.

These factors use the reference rate. In fact all activation
copy counts divided by 16 and 4096 have a common factor two in
the numerators, absorbed by the change from 65536N to 32768N.
On a marked activation multiply by its profile at t, before
adding over t. A departure or visit at slot zero is short,
as is a send at zero or one. The other exits are long by
[blocks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754DeltaReturn.lean) with release radius
two on a [send](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsSegment.lean) and one otherwise
by [Choice.radius](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairChoice.lean).
Multiply the factors with separate variables for long and short
exits to read a,b.

For full occupancy require k>0 and i>0. For each subset M of
the three interior times forbid all streaks whose occupied
times intersect M. These times are [l,r] **including** the
departure time. A visit or send contributes no occupied time.
Sum the products with sign (−1)^|M|. Each outcome is left with
coefficient one exactly when it has a center at all three times.
This gives the nonflat bins. Use (7) again with no occupancy
test and z=1, and subtract their sum to get the flat numerator.

## 6. Prefix maxima and upward rounding

Each V_j is nonnegative and weakly decreasing in the lane on
0,…,48. At 11 this holds for every witness separately, since
increasing the lane increases the threshold or leaves it zero.
The maximum retains this property, including the empty case.
In the exact backward recursion the successor lane maps are
monotone, and all coefficients and the constant payment are
nonnegative. This proves the assertion by induction without any
physical comparison.

Now fix the exit counts, the input lane and a nonnegative
decreasing successor vector. Its payments y in the order of §5
decrease weakly. Flat is always paid at lane zero. Increasing
β can only increase the successor lane for each fixed shift of
σ and χ. Averaging over these shifts preserves the order.
For weights c with prefix sums C and final position f, use

    Σ_i c_i y_i = C_f y_f + Σ_(i<f) C_i (y_i−y_(i+1)).             (8)

Replace the prefix sums for a marked fresh row by the maximum
over the four profiles at each position. An absent exit has all
weights zero. The new prefixes still increase weakly, so their
successive differences are nonnegative. By (8) the new row
dominates each possible profile. This is valid for one profile
fixed throughout the sum, although the maxima may differ across
positions and exits.

Apply the σ split, if any, with i₄=i on the first block.
In a list indexed by 0,…,20 place the flat amount at zero and
each other amount at ν=5+β−m+s′. This is in 1,…,20 since m≤4
and the only negative s′ occurs at m=0. Divide by D and take
ceilings of the prefix sums on the grid 2^(−60). Again take
differences from an initial zero. By (8) this gives a further
upper bound, separately for every quota shift v. Write E_ν for
the resulting integers with the common factor 2^60 included.
The [laneMix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductStore.lean) for a
successor vector Y is precisely

    E_0 Y(0) + Σ_(ν=1..20) E_ν Y(cl(r,ν−5+v)).                     (9)

The split on σ is done **before** clipping. No convexity
assumption on V, on the compressed profile row or on the
rounded data is used.

## 7. Interpolation in the older count

For fixed j,k,x,y,h write W=min(q,9)−k−x−y−h. We only need
states with 0≤w≤W. At incoming blocks 4 through 10,

    V_j(k,x,y,h,w,r)
      ≤ (1−w/W) V_j(k,x,y,h,0,r) + (w/W) V_j(k,x,y,h,W,r)         (10)

when W>0. If W=0 store just zero for the older count.

To see this, fix the entire next page. In the exact recursion
the only dependence on w is in the selection weights, including
those of the discard payment. Indeed the quota is used at j=3,
the tests (2) ignore w, and (3) and the next interpolation
weights do not involve w. The exception for t=1,l=0 in §4 is
affine. For all remaining terms expand

    (1+Rz)^(n−w) (1+2z)^w
      = Σ_b binom(w,b) ((2−R)z)^b (1+Rz)^(n−b).

Here W≤n and 0≤R≤2. For b≥2 the second forward difference of
binom(w,b) is binom(w,b−2). The other two cases have zero second
difference. Thus every coefficient Z_t is convex on these integer
points. All other factors are nonnegative and fixed, even the
ρ^n in the failed selections. Nondecreasing first differences
give (10). This argument uses **exact** selection weights. Taking
their ceilings first would need a separate justification.

For a child in (3), the new W equals

    W′ = min(q,9)−k−x−y−m,      0≤h−l≤W′.

It is independent of the exit. For 3≤j≤9 use (10) on the child,
replacing an interior h−l by zero and W′ with weights
(W′−h+l)/W′ and (h−l)/W′. Keep the actual count in all other
cases. In particular it is retained on entry to block 3 for Q
and on entry to 11 for the guard.

## 8. Backward comparison and the two grids

We can now prove the uniform bound claimed at the end of §3.
At 11 we already have V_11. Suppose V_(j+1) bounds every
continuation of every retained labelled prefix at that depth.
Fix the prefix to j and its input lane. Pay J_j(S) for the
first failures. At each retained choice of labels and runs we
may use V_(j+1) with state (3). Apply (10) where appropriate.
Every amount is nonnegative, so extending to all eligible run
tuples and using the upper rates is valid. Average the block
words with §§5–6, using (8) on the successor vectors from (10)
at each fixed exit, then sum the selection weights of §4.
The quota vector is fixed by S,t. Thus it can be applied after
grouping. These operations bound the original tree on **actual**
histories by a sum of table reads. In particular no physical
history realizing a substituted endpoint is needed.

For each of those reads combine the weight in §4 with the
interpolation fraction and quota probability. Multiply by 2^20.
This gives `mkExactItemOf.wt` in
[exactOffersOf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommonV2.lean).
Its shift is v, with exactly the successors (3) at the indicated
older count. The other factor 2^60 is already in (9). The
constant payment is 2^(p_(j+1)+80) J_j by Product scalar.
Finally

    p_(j+1) + 80 = p_j + 68.

Thus dividing `stepSum` by 2^(p_j+68) gives exactly this
upper bound in unscaled units. By
[CstPhysV2_step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCstDefsV2.lean) it is
V_j(S,r). This completes the induction. Restoring the initial
d^(q−k₀) proves (1).

For the fee, [modelRecurV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPModelRecurV2.lean)
also needs the nonnegative terminal bound and `hGV2`. With the
corrected common pin, [Quiet helpers §3](Uniform2754WorkerThreeQuiet.md#3-the-corrected-guard-inequality)
gives the comparison at the stated means and histograms.
It would be invalid to invoke this step with the unrestricted
pinned sets at the linked revision.
With that same correction to the witness predicate in the model,
[CellTableCV2.bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellTableCV2.lean)
uses (1), `hfeeAt` and the model for a checked receipt. The
hypotheses include the actual edge and quota data, the full
radii, and that receipt. The root law in Product root is essential.

For the positive-part grid repeat the argument with (z−θ)₊
and its own threshold constant and terminal test. The tests
in Product pairs and Quiet helpers still apply. The linear
terms are identical. In either grid, ceilings on the final
selection factors, payments and page entries are upper bounds
by nonnegativity. The generic
[excess](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProduct.py) and
[fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidatePinnedBounds.py) calculations apply
the quota shift to the input of the contracted rank row. This
can be slightly more conservative than (9). For any v≥0 and
rank shift h,

    cl(cl(r,v),h) ≤ cl(r,v+h).

For r=0 both sides vanish. Otherwise a preliminary upper
clamp can only reduce the sum and no lower clamp is needed
for r+v. Since the successor vector decreases, the earlier
clamp bounds the combined shift from above in **cost**.
At lane zero the two operations agree. Packed arithmetic and the
separate aligned cells require their own checks.

## 9. Reproducing the integer rows

Run from this directory, with assertions enabled.

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductRank.py
python3 -IB scripts/Uniform2754WorkerThreeProductRank.py --compare ../..
```

[ProductSignals](scripts/Uniform2754WorkerThreeProductSignals.py)
evaluates (4) at each grid point and takes forward differences
one coordinate at a time. This uses the words reconstructed by
[EarlyWords](scripts/Uniform2754WorkerThreeEarlyWords.py).
[ProductRank](scripts/Uniform2754WorkerThreeProductRank.py)
multiplies the factors, sums the masks, performs (8) and the
σ split, and differences the rounded prefixes.

For packing the polynomial in z, use z=2^192 with unbounded
signed arithmetic during (7). The **true final coefficients**
are nonnegative and sum to at most 4D since center prices sum
to one, the four reference activation slots together cost at
most 96/32768, the marked factor is at most four, and the sum
of the weights in (4) is at most one. For k+m≤8, m≤4 and
N≤2025 we have 4D<2^188. Thus the unpacking is exact. To
evaluate the total at z=1, use reduction modulo 2^192−1 only
on the individual factors and signed grid coefficients before
multiplication. The factors are small and nonnegative. Even
grouping all grid points with the same factors, the absolute
signed coefficient at one is at most
17^4 · 8 · 16 · 2048 · 2025 < 2^46, using four-bit digits,
eight masks and sixteen difference terms. The least absolute
residue therefore suffices.

Before rounding, sum the ordinary rows over a,b at fixed i.
All 184 applicable (shape,k,m) vectors, including zero entries,
agree after removing the factor 2048 with the independent
[target-word count](scripts/Uniform2754WorkerThreeProductLinear.py).
After rounding there are 5,863 nonzero rows. With each key
(shape,role,k,m,a,b) followed by 21 integers, lexicographically
sorted by key, one space between decimal fields and a final LF
on every line, their SHA-256 agrees with
[CandidateProductRows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProductRows.py).

```text
8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056
```

The optional comparison reads the
[shared bank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductEBankDefs.lean)
and the [pilot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCell6_16Defs.lean).
[ProductEdges](scripts/Uniform2754WorkerThreeProductEdges.py)
checks the shape and group indices, the group decoder and the
low-bit-first placement of subtrees. In
[EdgeBank.build and get](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommon.lean)
a subtree with base b and stride s at depth d reads leaf b+sn
for local address n<2^d. This follows by induction, using the
parity of n then replacing it by ⌊n/2⌋. Each packed edge stores
two four-bit exit counts, a 21-bit mask and the nonzero weights
in successive 60-bit fields starting at bit 29.

All 5,138 shared entries match, excluding just shape 3. All 1,702
pilot entries match. At q=6,u=16 the pilot also omits shape 2,
requires k+m≤6 and uses the marked older row only at m=1.
Both comparisons passed on Python 3.11 and 3.14. These checks
are independent of any older incomplete radius definitions.
