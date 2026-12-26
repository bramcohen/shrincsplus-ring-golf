# Integer plans for the projected part of the late bill

**External paper estimate.** The plan argument has been checked
against the definitions. Two calculations reproduce the arithmetic.
The Lean build remains open. In ticks of 2⁻²⁰ µG the result is

    pooled projected ≤ 89,133,172 ≤ 89,609,654.

This gives the numerical target of O1 in [the checklist](../CHECKLIST.md)
on paper. Combining the projection with the
[direct calculation](Uniform2754WorkerThreeLate.md), the
[incomplete bound](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean)
and [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
gives the following conditional bound. See [the status of each term](Uniform2754WorkerThreeTrialMean.md#51-alternatives-without-the-paid-terminal).

    2^20 · 10^6 · Edge.late ≤ 665,816,948 + 89,133,172 + 384,789,314
                            = 1,139,739,434.
    10^6 · Edge.late < 1,086.940226 µG.

The [batched allowance](../../src/Uniform2754ChainPhysicalInvoiceBatched.lean)
is 1,199,570,944 ticks. The margin is 59,831,510 ticks. One can also
keep the older projection allowance in
[weightedLateAt](../../src/Uniform2754ChainLateProofDpWeightedClose.lean).

The [calculation](scripts/Uniform2754WorkerThreeLateProjection.py)
constructs the plans with integers and rational numbers. The proof uses
the mathematical results and definitions on
`1a72f82bd73ed78793bd58ca454b82a85abbea00`. It does not require the
floating-point output, saved price or plan files, or generated Lean
modules containing the plans. It is an external proof of these finite
inequalities. For the correspondence below the same price and
plan definitions were also checked at `3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee`.

| Zero-based date | Width 16 | Width 32 | Width 64 |
|---:|---:|---:|---:|
| 32 | 35,574,102 | 12,355,806 | 858,983 |
| 33 | 14,777,674 | 6,259,695 | 335,876 |
| 34 | 5,968,240 | 2,519,273 | 96,474 |
| 35 | 7,586,292 | 2,615,895 | 169,396 |
| 36 | 7,003 | 1,755 | 29 |
| 37 | 3,842 | 969 | 22 |
| 38 | 1,159 | 294 | 18 |
| 39 | 279 | 78 | 18 |

## 1. Which statements suffice

Use j for the date, k for the width index, W=16·2^k and n for the
load. The Lean load index is n−1. By
[SharedComplete and sharedProjection](../../src/Uniform2754ChainLateProofDpSharedTotal.lean)
we need one `censusCharge` bound per triple (j,k,n). The widths are
16,32,64 and the last load is 28. The first loads are 10 on dates
32–34, 9 on date 35, and 11 on dates 36–39. This gives
3·(3·19+20+4·18)=447 entries. The script checks exact key coverage
and rejects duplicates. Define the other entries of `SharedCharges`
to be absent, hence zero in the total.

Partition each date and width by the inclusive upper endpoints of
[groups](../../generators/Uniform2754LateWeightedShare.py), producing
50 groups. Write M for a group's upper load. Each application of
[sharedCharge](../../src/Uniform2754ChainLateProofDpSharedCharge.lean)
uses three factors U,H,Z ≥ 1 and two facts.

* A plan gives `Shared` at that entry, with initial price ≤ cap/2^256.
  The plan is checked at M and applied at n≤M.
* A [packedReceipt](../../src/Uniform2754ChainLateProofDpPackedCheck.lean)
  bounds the charge using that cap and the same three factors.
  This comparison is made afresh at n.

The choice of factors and the construction of the plan need no optimality
claim. All proposed parameters and cells are checked in the inequalities
they will be used in.

## 2. Profile prices

For each j let h=min(11,45−j), and put s=min(10,43−j) through j=35,
s=10 later. For a profile (a,b,c) in
[grid n](../../src/Uniform2754ChainLateProofGrid.lean) take the product

    P(X) = (1+8X)^b (1+4X)^c (1+2X)^(a−b−c) (1+X)^(n−a).

The ranges are 0≤a≤n, 0≤b≤3, 0≤c≤1, b+c≤a. These are the
[profile rates](../../src/Uniform2754WorkerProfileCoef.lean). As in
[Packed.poly](../../src/Uniform2754ChainLateProofDpPacked.lean), read
the digits of P(2^96). No carry is possible because P(1) ≤ 9^28 < 2^96.

For 3≤m≤n+2 use d=m−2 when h=11 and m≥12, d=m otherwise. Retain the
terms with d≤n and min(m,11)>s. This is the union of the
[tableSizes](../../src/Uniform2754ChainLateProofDpCheck.lean) terms in
`packedCost`, since [classOf](../../src/Uniform2754HighSourceOrbitClasses.lean)
is min(8,m−3). Compute

    C(j,n,a,b,c) = Σ_m N(h,m) · d! · [X^d] P(X) · 2048^(n−d),

where N(h,m) is [count h m (−1) 0](../../src/Uniform2754ChainLateProofCount.lean).
Here is a direct implementation of the shape bound used in
[moment](../../src/Uniform2754ChainLateProofMoment.lean). Start with mass 1
at (−1,0). For each pair (l,r) with mass v, and for each half-width
w=1,2,4,…,2^(h−1), set

    x = 2w floor((r+w)/(2w)),   A = max(0,x−w),   B = min(2^h,x+w).

If l<A≤r<B, add v to (r,B) in the next layer. Sum masses with last
coordinate 2^h after m layers. This is the forward form of the same
recurrence. By [general and decode](../../src/Uniform2754ChainLateProofDecode.lean)
it bounds the template cardinality for h≤11, m≤30. Those are exactly
the size restrictions needed here. Thus one may take this N as
`shapeCount` in the paper argument, including in place of the omitted
profile table. The use of `shapeBound` in `moment` only requires an
upper bound and multiplies it by a nonnegative moment.

For the three parameters of a group write C(a,b,c)=C(j,M,a,b,c).
Round each of the following positive ratios up to a multiple of 1/4096.

    U = round↑(C(6,1,0)/C(5,1,0))
    H = round↑(C(5,1,0)/C(5,0,0))
    Z = round↑(C(5,1,1)/C(5,1,0)).

Check U,H,Z≥1. For a particular load n in this group use the envelope

    A(j,n) = max_(a,b,c) C(j,n,a,b,c) / (U^a H^b Z^c).

This is a finite rational maximum, so its numerator and positive
denominator satisfy `packedTest` by cross multiplication. The code
also checks the integer form of
[degreeScale](../../src/Uniform2754HighSourceTop.lean)=1 at (k,j+1).
In fact with L=2^(j+1) it checks

    2048 (floor((WL+2048)/2049) − floor(L/2049)) ≤ (W−1)L.

These comparisons establish the envelope in
[packedTariff](../../src/Uniform2754ChainLateProofDpPackedTariff.lean).
For cap as below the final tick charge is

    ceil( Wgt(k,n) · 2 min(1,2n/2^h) · A(j,n) · cap / (2048^n · 2^256) ).

Here Wgt is the physical weight in [Late §1](Uniform2754WorkerThreeLate.md),
including the unit cap. The minimum is exactly
[leafFactor n (j+1)](../../src/Uniform2754ChainLateProofLeaf.lean).
This last ceiling verifies the price comparison in `packedReceipt`.

### Two different digit widths and the physical weight

Use the [profile order](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754WorkerProfileCoef.lean#L12-L16)
in the [product recursion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPacked.lean#L7-L13).
For b+c≤a it appends exactly b factors of rate 8, c of rate 4,
a−b−c of rate 2 and n−a of rate 1. Thus the product equals P(2⁹⁶)
even before taking digits. The [96-bit digit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPackedDigits.lean#L6-L10)
at d is the coefficient used above. By contrast the
[shape radix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofCheck.lean#L9) is 2¹¹².
The corresponding packed polynomial has coefficients N(h,m) for
0≤m≤30, bounded by 11³⁰ < 2¹¹². In particular
[`decode` and `general`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDecode.lean#L21-L43)
give the coefficient and template bound directly. Replacing the
[excluded profile module](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/tables/EXCLUDED.csv#L286) in a build would
require supplying its interface. For the shape bound here one can
use `digit (packed h (−1) 0 31) m` without any stored lookup.

For clarity, the following is the evaluation of
[`scale`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDefs.lean#L27)
times [`unitCap`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29HeavySum.lean#L7-L8) in
[`packedScale`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPackedCheck.lean#L24-L34).
Let Bₖ be the [integer bank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Pooled.lean#L8-L14) and put

    p = (960·312, 960·100+32·312, 32·100),
    z₁ = 5·960+6·32,         z₃ = 5·312+6·100,
    Zₘ = 2¹⁸ z₁ z₃ − 36(614407+512·82) − 512 z₁·6·2,
    R = 2⁸¹·39·135·255¹⁵·⌊2⁶²/255⁶⌋·4002 / 2¹²⁹,
    Wgt(k,n) = (2¹⁸ pₖ Bₖ[n] / 2²⁰⁰) · 10⁶ · 2²⁰ · R · (745,820,828)ₖ / (29 Zₘ).

Indeed [`commonPrice`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Normalize.lean#L7-L24) at n−1
reads position n. The [dimensions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Short2755.lean#L15-L26)
give [`npos` and `acc`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Short2755.lean#L64-L76), hence
[R = acc · 2¹²⁷](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Heavy.lean#L29). The remaining ratio
uses [`Zm`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Windows93.lean#L9) and the
[slot rate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Alias29Distinct.lean#L8-L9). These are the factors
in `weights` of [the producer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/docs/reduction/scripts/Uniform2754WorkerThreeEarly.py#L24-L50).
The factor 4002 is inside this fixed input price. It is not replaced
by the candidate fuel when applying a later rescaling.

## 3. Building a plan

The [plan script](scripts/Uniform2754WorkerThreeLatePlans.py) follows
[Recipe](../../src/Uniform2754LateWeightedRecipe.lean).
Write D=(L,V) for the next table and R₀ for its previous ratio.
Initially L=1, V identically 1 and R₀=1. Process t=j,…,0.
Put B=4 floor(j/4) and start=B−12 when j mod 4 is 0 or 1,
B−8 otherwise. The factor φ is L for t<start and 1 later.

### Growth

For each pair of bits p,f take the six averages

    T_c = Σ_(i=0)^5 binom(5,i) φ^(5−i) V(c+i,p,0,f)    (0≤c≤5).

The common divisor 32 in `Table.avg` cancels. Let R be the upward
multiple of 2⁻¹⁶ of the larger of 1 and

    (φ + max(R₀, all T_(c+1)/T_c with T_c>0 and c<5)) / 2.

Set z=2R−φ and check R₀≤z and all twenty inequalities
T_(c+1)≤z T_c, including zero denominators. These are
`checkGrowth`.

### Cells

For each center count k′=0,…,5 and bit p use the allowed streaks d
and flags f. Here 0≤d≤t mod 4 only for p=0 and 1≤k′≤3,
with d=0 elsewhere. A true flag requires start<t and t mod 4≠0.
Let y=M−k′−2p. Compute the quadratic q(X) of
[Frame.full](../../src/Uniform2754LateWeightedFrame.lean)
at capacity y. The following details specify how to verify the
implementation against that formula.

1. For a point rate with plain and old values a,b the affine polynomial
   is ya+(b−a)X. The point ceilings in
   [ExactPrefixFold](../../src/Uniform2754LateExactPrefixFold.lean)
   use denominator 2^48. The four calls use distances 2049 and 1024
   at t with return limit 9, then 1024 and 1023 at t+1 with limit 8.
   The age tested in all four calls is that at t. Apply
   [the two regimes](../../src/Uniform2754LateWeightedPrice.lean)
   before and from start. The last two affine polynomials are multiplied.
2. Sum over i=0,…,k′, restricted to i=k′ on the last date. Use mode 0
   when p=0 and all three [modes](../../src/Uniform2754LateWeightedIdle.lean)
   otherwise. For next count s=i+[mode=2] the weight is

       binom(k′,i) · multiplier4(p,discount,mode) · φ^(k′+2p−s) / 2^(k′+2).

   Here discount means j≤t+8 and f=0. In each `go` use the
   [rank and inflation](../../src/Uniform2754LateWeightedWalk.lean),
   [charge and streak](../../src/Uniform2754LateWeightedContext.lean)
   and [first tag fee](../../src/Uniform2754LateWeightedTags.lean).
   The next flag and streak reset at the end of the four-slot block.
3. Group the weighted terms into the constant idle part and coefficients
   for the first two affine polynomials and the product. For an extra
   move, let S, J, F denote the skip, join and leave continuations
   with the factors in `go`. The two coefficients before weighting are

       near = (φ S + J)/2
       far  = φ (S/2 + F/2^[discount and p=0]).

   The product gets the extra skip with pending set only when i=k′.
   All extra terms vanish on the last date. Adding the corresponding
   linear and quadratic coefficients gives q exactly by distributivity.

For the common excess e take the upward multiple of 2⁻¹⁶ of the maximum
of zero and (q(1)−q(0))/q(0) over the cells with k′=0 and q(0)>0.
For each cell take the largest of

    q(x) / (1 + xe + binom(x,2)e²)      for integer 0≤x≤y.

Round up in units of 2⁻¹⁶⁰ and keep 53 significant bits, again rounding
up. If v is the resulting value, form

    A(X) = v (1 + Xe + X(X−1)e²/2) − q(X) = a + bX + cX².

Encode the first i with i=y or b+(2i+1)c≥0, starting at i=0.
Use the [68-bit field](../../src/Uniform2754LateWeightedRecipe.lean)
with a 53-bit mantissa, 8-bit shift and 7-bit index. Here i≤y≤28.
The script decodes the proposed word and checks
[Poly.check](../../src/Uniform2754LateWeightedPoly.lean) exactly.
It tests A(0),A(y)≥0. For c>0 it tests A(i)≥0, b+(2i−1)c≤0
when i>0, and b+(2i+1)c≥0 when i<y. These are the two adjacent
differences of the convex quadratic. For c≤0 the endpoints suffice.

### Applying the checked step

These checks give `Recipe.check` at every date. Replace L by L(1+e).
The new value at (k′,p,d,f) is the recorded cell at min(5,k′), times
R^max(0,k′−5), with the additional factor U^(k′+2p) exactly at start.
Take the new previous ratio to be R, multiplied by U at start.
These are `grid` and `nextRatio`. Starting with `Suffix.last`, apply
[Suffix.extend](../../src/Uniform2754LateWeightedSuffix.lean) once
per date. For n≤M set

    cap = ceil(2^256 Σ_(i=0)^n binom(n,i) (W−1)^(n−i) V(i,0,0,0) / W^n).

This is the ceiling of the scaled
[initial price](../../src/Uniform2754LateWeightedInitial.lean).
Therefore [Suffix.shared](../../src/Uniform2754LateWeightedShare.lean)
applies at n. The script also compares this cap with the result of reading
the opening word directly. All hypotheses of `sharedCharge` have now
been checked. Summing its conclusions on the keys in §1 proves the bound.

### Why checking the largest load suffices

Every grid constructed at t has a tail equation starting at center 5.
For k′≥5 the next center value uses the same field and one more
factor of R, and one more U at start. This is
[`grid_tail`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedRecipeProof.lean#L41-L52).
Applied to the grid at t+1, the ratio is R₀≤z in the growth test. The five
averaged inequalities per pair of bits pay the smaller counts.
In [`Recipe.pass`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedPass.lean#L11-L52)
a nonzero run forces p=0 and 1≤k′≤3, and a true flag forces
start<t off the block boundary. This puts each required cell
in the checked list. Since L≥1, [`vertex_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedRecipeProof.lean#L53-L64)
transfers the reserve calculation to the rational stage. Splicing
the new plan at t leaves the series at all later dates unchanged,
as used in [`Suffix.extend`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedSuffix.lean#L38-L61).

The transfer to a smaller load is [`atLoad`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedShare.lean#L8-L33).
It changes only `lanes`. In particular the row's start, block
and width, the fee for the first tag, and the entire grid series
constructed at M stay fixed. For a state valid at n the number
of unoccupied lanes n−busy is at most M−busy, hence at most
the capacity of the checked stage. Apply `full_sum` with this
inequality, then the stage bound at the clipped inactive count.
[`Pass.local_load` and `upper_load`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedShare.lean#L38-L71)
use the reset and eligibility **at n** to do this at every date.
Finally [`Suffix.shared`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedShare.lean#L75-L89)
recomputes [`Table.initial`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedInitial.lean#L9-L21)
at n, with the n-lane binomial distribution. This last operation
is why each load still needs its own cap.

### Terminal and census comparison

For [`compatible`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateExactPrefixFold.lean#L194-L202)
write a for the final count. Let X be bit 3 or a nonzero center,
Y be bit 2 and W′ be bit 1. Put D = [j = block] and let B′ be
bit 0 times D. Treat the bits as integers. Compatibility fixes
the first coordinate to a and restricts the other two by

    min(a,X+Y+D W′) ≤ b ≤ min(a,X+Y+W′),      0 ≤ c ≤ min(B′,a−b).

In particular b+c≤a, so the profile envelope applies. Each
coordinate pair occurs at most once. Enlarge the c range to
0,…,B′. For b sum over the image of the unclipped interval
under v ↦ min(a,v). Since H≥1, clipping and merging equal values
can only decrease the sum of H powers. Hence the total compatible
weight is at most

    C U^a · (1+Z)^(B′) · (if D then H else 1+H)^(W′) · H^Y · H^X,

where C is `packedPrice`. At a valid end state a nonzero center
already forces bit 3. Thus the four factors are exactly
[the four flag fees](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedTags.lean#L8-L17).
The end grid has every entry and L equal to 1. This proves the
terminal inequality used by [`grid_finish`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedFinish.lean#L24-L43)
in the exact-count namespace.

[`grid_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedFinish.lean#L44-L65)
now gives the root sum at most C times the initial price.
In [`Shared.apply`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedShare.lean#L91-L102)
this is ≤ C · cap/2²⁵⁶. Take the item weights to be
`profileTariff` times `Load.unitCap`. The coordinates recent,
high and mid determine a profile, and [`packedEnvelope`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPackedTariff.lean#L58-L67)
gives the cap hypothesis and final tick inequality. Applying
`unrounded` termwise with the nonnegative tariff gives
[`Shared.census_sum`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedShareCensus.lean#L9-L26).
This is precisely where [`sharedCharge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpSharedCharge.lean#L15-L29)
uses the unit cap already included in Wgt. There is no second
unit cap to multiply into the tick ceiling.

## 4. Replay

From this directory use Python 3.11 or later with assertions enabled.
The default computation uses only the standard library and public source
files. The trace lists the group endpoints and three factor numerators.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --trace
```

The computation checked 50 groups, 1,762 steps, 36,984 cells and
64,992 profile comparisons over 447 prices. The width totals in order
were 63,918,591, 23,753,765 and 1,460,816 ticks. The trace was identical
on arm64 under Python 3.11 (33.90 s, 33,914,880 bytes peak resident)
and 3.14 (31.98 s, 37,109,760 bytes).

The two SHA-256 values below are over integer lines in group order.
Use decimal with single spaces and a final LF except that the packed
word is lowercase hexadecimal without a prefix.

* For each step in increasing t write j, k, M, t, excess numerator,
  ratio numerator and packed word. Both numerators have denominator
  65,536. The digest is
  `f8c3c14b5a57398ad8d689fc4504dc06185f4b7c040d3eb811745150d856df4a`.
* For each n in increasing order write j, k, n, M, the three factor
  numerators over 4096, the reduced envelope numerator and denominator,
  cap and ticks. The digest is
  `db5ae4316e440612b4d4d5a55a9e44dae8440ccbb814df5ffb0d272d58b01491`.

### Exporting the integer plans

From the repository root, with the two generators at
`3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee`, use

```sh
tmp=$(mktemp -d)
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeLateProjection.py \
  --trace --export "$tmp/inputs"
python3 -IB generators/Uniform2754LateWeightedShare.py \
  "$tmp/inputs/LatePlans.txt" "$tmp/lean"
python3 -IB generators/Uniform2754ChainLateProofDpSharedRows.py \
  "$tmp/inputs/SharedPrices.txt" "$tmp/lean"
(cd "$tmp/lean" && export LC_ALL=C && shasum -a 256 Uniform2754*.lean) > "$tmp/manifest"
shasum -a 256 "$tmp/manifest"
```

The export directory must be new. Only the 50 used plans are
written, in group order. On each line the first six integers are
j, k, M and the three factor numerators. The two unused diagnostic
fields are zero. The remaining j+1 fields are the steps in increasing
t, each with the two numerators and hexadecimal word above, separated
by commas. The price file consists of the 447 lines whose digest is
given above. The exporter reads both files back through the
[plan parser](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/Uniform2754LateWeightedShare.py#L28-L40)
and [tariff parser](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/Uniform2754ChainLateProofDpSharedRows.py#L15-L28)
and compares every field used.

The [plan generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/Uniform2754LateWeightedShare.py#L56-L95)
emits one module per group. It uses the same M for all n in the group,
and a separate opening ceiling for each n. The [tariff generator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/generators/Uniform2754ChainLateProofDpSharedRows.py#L31-L82)
uses n−1 for the Lean load index. For each triple it refers to that
group's `bound` at n and the corresponding `packedReceipt`. There
are 24 modules of tariff checks and one aggregate. The aggregate's
`sharedSum` statement uses **89,133,172** ticks.

| SHA-256 input | Digest |
|---|---|
| `LatePlans.txt` | `673b8464026efb663588bd068a4875538733261eb7e556b8dbf3ab007ab3cb85` |
| Manifest of 75 modules above | `6f293ff0281f57da0020577641df93e6b2b15d2f31fdc2f10ebcac49199e8a4e` |
| `Uniform2754ChainLateProofDpSharedRows.lean` | `308d97e8c7d9e1c1e8c8f7bbc97f3bf5cd46a5e2f02e00529ed39cacc98ce0b0` |

Python 3.11 and 3.14 gave identical inputs and generated sources.
All 1,762 steps and 447 price, ceiling and load references were
checked against the exported records. These checks cover generation.
The Lean proofs still need to be built. Keep this output separate
from the [published tariff manifest](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/README.md#L30-L61)
for the older allowance of 89,609,654 ticks.

### Checking the exported inequalities

The [second reader](scripts/Uniform2754WorkerThreeLateCheck.py)
takes just the two text files and the public bank and rank constants.
Run it from the repository root after the export above.

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeLateCheck.py "$tmp/inputs"
```

It imports neither the producer nor either generator. It uses
[`join`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDecode.lean#L29-L34)
in decreasing order of right endpoint for N. The interval beginning
at r−((r+w) mod 2w) and ending 2w later is precisely the one in §2
before clipping. Each successor has strictly larger right endpoint,
so all required values are available. It multiplies the profile
polynomials coefficient by coefficient and checks the packed identity.

The reader decodes the 42 fields in order. It averages five times
by the two-term recurrence. For each required cell it sums the
individual modes of `Frame.full` at x=0,1,2. The reserve is quadratic,
so for its three values A₀,A₁,A₂ the exact value at every integer x is

    A₀ + x(A₁−A₀) + binom(x,2)(A₂−2A₁+A₀).

All three samples use the same y, always at least 2. The reader
checks every x in [0,y] and both applicable neighboring differences
at the encoded index when the second difference is positive. For
the opening price it adds one lane at a time by replacing neighbors
v,w by ((W−1)v+w)/W. The binomial theorem gives §3's formula after
n replacements. The reader checks equality of both ceilings and
requires equality at some profile in each envelope test.

Both runs checked 848,952 integer arguments, including both endpoints
of each of the 36,984 cells. Python 3.11 took 22.17 s with peak
resident size 37,126,144 bytes, and 3.14 took 19.72 s with 39,043,072
bytes. Both reproduced the three width totals and 89,133,172 ticks.
For comparison, all 186 shape counts, 59,920 profile coefficients,
60 physical weights and 64,992 costs agreed with the producer.

### What remains for Lean

At the pinned revision [Finish](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedFinish.lean#L1-L6)
imports `Uniform2754LateExactWeightedTerminal` and
[Tags](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedTags.lean#L1-L6)
imports `Uniform2754LateExactPrefixSignals`. Both are generated
outside `src/`. Use [the exact prefix instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/README.md#L189-L206).
I checked all 124 files against the public manifest on both Python
versions, including [Signals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/Uniform2754LateExactPrefix.sha256#L100)
and [WeightedTerminal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/data/Uniform2754LateExactPrefix.sha256#L120).
In that generated file line 143 gives `terminal_bound` in
`Prefix.Exact.Weighted`. The tracked
[ordinary version](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754LateWeightedTerminal.lean#L142-L158)
uses the other row and state types. The generated copy of
`ExactPrefixFold` matches the tracked one byte for byte.

These source checks leave the Lean build open. For example,
`DpSharedCharge` reaches `ChainLateProofMoment` via `DpPackedTariff`,
`DpPackedCheck` and `DpCheck`, hence still needs the excluded
`ChainLateProofProfiles`. The new generated `weightedProjection`
would have conclusion `pooled projected ≤ 89133172`. Combining
it with the two other bounds via [`pooled_split`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPooled.lean#L18-L29)
would give the tighter sum. For the batched target one can instead
instantiate [`pooledFitAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpPooled.lean#L61-L67)
at these three numbers. Replacing the generated files alone leaves
[`weightedLateAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3a8c00fb4b2fb21c84b35c868163ecc1b022b5ee/src/Uniform2754ChainLateProofDpWeightedClose.lean#L7-L10)
expecting the older constant.

### Optional check of the previous plans

The separate command below takes a directory with `LatePlans.txt` and
`SharedPrices.txt` from the [existing generator](../../data/README.md#reproducing-the-weighted-late-inputs).

```sh
python3 -IB scripts/Uniform2754WorkerThreeLateProjection.py --audit /path/to/inputs
```

This checks the 50 plans used by the shared groups. The other proposals
and the floating-point diagnostics are unused. With those plans the
unadjusted ceiling sum is 89,163,390. Reapplying the generator's factor
1005/1000 before each ceiling and its additional tick reproduces all 447
published price lines, totaling 89,609,654. Their hash is
`10d325835aa5e01a0589b6135e0c7f3e029f84a4d6a7072d98bf5097e3948b46`.
The locally generated plan file had hash
`bcde800ec79deb708d2338a71da55ff4d40791a1162ca4aa5ed1f83e36aa38f9`,
different from the reference file. The inequality above uses the
exact construction in §§2–3 and is independent of that comparison.
