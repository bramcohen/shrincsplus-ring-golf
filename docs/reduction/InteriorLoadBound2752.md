# J3 — one falling-factorial calculation per load for the interior H table

This supplies the numerical part of [Joint closure §3.3.2](InteriorJointClosure2752.md)
for the non-triple branch. The output at fixed q is a vector of
3 × 7 arrays, one for each sampled rate. Its length is at most 14.
All formulas here use natural numbers except for the signed demand c.
The proof also works on the complete vector of 2q+5 integer rates.

## 1. What to compare

Use [Frozen](Uniform2752InteriorFrozen.md) and the tuned
[grid](scripts/Uniform2752InteriorGrid.py). For each band [a,b]
take the coordinatewise maximum of the arrays at b and at the
following interior samples belonging to that band.

    (14,22) (20,20) (22,22) (24,39) (26,27) (27,55) (28,38) (28,43)

There are **eight** extra points, 208 samples in 200 bands.
My independent scan of the 925 rates found 23 adjacent decreases
and exactly the eight points above with a coordinate exceeding the
end of its band. This corrects the count in [Band ends](Uniform2752InteriorBandEnds.md).

Two propositions have different proofs.

* For physical payment at rate r ≤ b fix the legal marker choices
  from b for each profile before naming the outgoing heads. The
  feasibility tests on m and c, the gap and menu, and the number
  k of prescribed small markers permitted by the demand are
  independent of r. The stopping comparison in §2 chooses among
  legal bounds. The physical proof here needs the payment lemma
  for **any** such choice. For a fixed choice the only rate
  factor is the product of the positive parts of r−j for
  0 ≤ j < m+k, increasing weakly even for rational r. Thus the
  endpoint pays every such rate. Apply the nonnegative sums,
  maxima and ceilings in order. The additional samples preserve
  the original conservative table for reuse of the tick calculation.
* If an interface requires the actual algorithmic H(q,r) at every
  integer r, run §§2–5 with all integer rates and extract the
  maximum on each band. This directly certifies the comparison
  to the 208-sample table. It avoids any assumption about the
  stopping choice at a smaller rate.

## 2. Replace the while loop by intervals

Use the variables of [SieveUpperRef](../../src/Uniform2752InteriorBandSieveUpperRef.lean).
Let B=2048, S=2^224, d=max(1,104g), and Fₜ(r) be the falling
factorial of length t, zero for t>r. Discard a profile if m>q
or c>8(q−m). Put K=ceil(max(c,0)/8) ≤ q−m. For 0 ≤ j < K put

    Uⱼ = m+j + ceil(B(c−8j)d / (12g max(d,1024(j+1)))).

For g=0 use infinity for Uⱼ, representable by 61. Put U_K=0.
At stage j<K the condition for stopping is precisely r≥Uⱼ.
Indeed c−8j is positive, so moving the positive part of r−m−j
to the other side puts the threshold strictly above m+j when
g>0. When g=0 the increment is zero and the loop continues.

The unique active k is determined by

    Uₖ ≤ r < min({61} ∪ {Uⱼ | j<k}).

No ordering of the Uⱼ is needed. Induct on k with the running
minimum as exclusive upper bound. The next iteration receives
exactly the rates that passed every earlier comparison. The last
test at K is unconditional. Intersect each interval with r≥m+k
when computing its price, since every other rate gives zero.
Even intervals producing only zeros must update the running minimum.

## 3. A single term at each level

For fixed i, k and 0 ≤ l ≤ k use

    A = S (12g)^k choose(i+l,l) F_l(k) 1024^l
    Z = B^(m+k) (∏_{j<k} (c−8j)) d^l
    V_l(r) = ceil(A F_{m+k}(r) / Z).

Each c−8j in the product is positive. Multiplying the k successful
steps of smallLoop joins the m initial factors to the next k.
Multiplying the first l successive level ratios gives the binomial
and falling factorial in A. Round only after both products.

For h<7 use l=h−i if i≤h≤i+k, zero otherwise. For h=7 take
zero if i+k<7. Otherwise begin at l=max(0,7−i) and take the first
l=k or l satisfying

    (i+l+1)(k−l)1024 ≤ (l+1)d.

The ratio on the left divided by the right is decreasing, as
both 1+i/(l+1) and k−l are nonnegative and decreasing weakly.
This is the maximum over the terminal levels, including a tie.
These choices agree with levelsLow and levelsTop. Membership
in the interval of §2 makes the different k contributions disjoint
at each rate. Thus summing them, or bitwise OR after packing,
gives exactly one vector per (i,m,g,c,h).

## 4. Exact batched ceilings with no table of quotients

Pack n rates in increasing order in a natural number with base
D=2^1536. Write E=∑_{j<n}D^j and G=(D/2)E. Precompute F₀ through
F_q packed once by scalar falling products at the sampled rates.
Mask out the lanes outside the active interval to get X for F_{m+k}.
A contiguous interval [a,b) of lane numbers uses mask D^b−D^a.
Skip a zero mask or zero X.

One division of *scalar* naturals gives the following exact result.
Take s=168+bitLength(Z) and C=floor(A·2^s/Z). Then

    packedV = ((X*C + (2^s−1)*E) >> s) AND ((2^400−1)*E).

To see this let x be one falling product. It is at most 60^28<2^168.
The deficit Ax/Z−Cx/2^s is nonnegative and less than 1/Z for
x>0. Every strictly positive fractional part of Ax/Z is at
least 1/Z. A positive integer value can decrease by strictly
less than one, and zero stays zero. This proves equality of the
ceilings also at divisibility boundaries.

For an inexpensive check use A≤S·Z on nonempty terms, or check
directly that C·60^(m+k)+(2^s−1)<2^(s+400) and s+400≤1536.
The former suffices since Z has at most 925 bits. Indeed
m+k≤28, each positive c−8j≤224 and d≤13312 for g≤128, giving
11(m+k)+8k+14l≤924 bits of exponent. Thus s≤1093 and the
discarded low bits of a higher lane miss the kept 400 bits of
the previous lane. If the check fails, reject that shard or
use the scalar formula. No truncation assumption is needed.

For lane-wise maximum of u and v with digits below D/2 set

    w = ((G+u−v) AND G) >> 1535
    L = (w << 1536) − w
    maximum = (u AND L) OR (v AND ((D^n−1) XOR L)).

There is no borrow across lanes, and the high bit selects u
exactly on u≥v. For additions and scalar multiplications carry
a single upper bound per packed vector. Initialize each V by
2^400. For a weighted sum use that bound times the sum of the
nonnegative weights and require the result below D/2. After
division by an integer at least one the old bound remains valid.
This scalar check also covers addition over the three columns
at the end. It is enough to extract digits and use ordinary
ceildiv at the much less frequent payment divisions below.

## 5. Order of the finite sums

For each q share (m,g,c) interval lists across i. Within i compute
each surviving (m,g,c) vector of levels once. Take the following
sums with rates packed throughout.

1. For each (m,η) take the descending gap list of profilesFor.
   Drop m≤5 with g≤36, use c=4g−floor(caps[0]/4)−4η, and
   omit infeasible profiles. For i=0 use only the profile whose
   gap is exactly low, defaulting to zero. For i>0 merge with
   descending low rows, folding in each g≥low once by maximum.
   The invariant after a row is the maximum over the prefix
   with gap at least low, exactly bestAt. Multiply each level
   by the sparse column weights of that row from
   [bins_eq](../../src/Uniform2752InteriorBandSieveBinsLookup.lean).
   Sum across all keys and lows before dividing.
2. Separately for each short group use its own menu demands
   and take the maximum over profiles at each level. The Lean
   upper interface is [extra_le](../../src/Uniform2752InteriorBandSieveBound.lean)
   with the checked columns of [BoundAll](../../src/Uniform2752InteriorBandSieveBoundAll.lean).
   Traverse ch.2.2.2.wl once per column. For group id x use
   gL x for i and the menu from gP x for its profile vector.
   Repeated group ids can share that vector with their different
   weights. Grouping equal menus by adding their weights is exact
   by distributivity. Empty columns contribute zero.
3. For each i,h,column separately divide each of the two sums
   upwards by 91·26^i. Add these ceilings over i to get HRef
   or its certified upper bound. For first f and near age z,
   sum columns 7a+z over f≤a≤2 **at the same h**, then maximize
   over 0≤h≤7. The order matters. Finally take the maximum over
   samples of the band as in §1, before mixing.

In particular, for any proposed literal table, compare the
result of step 3 directly to its entries. The group coverage
theorem gives an upper bound. Equality of an arbitrary cover
with the original menus is unnecessary and does not follow
from coverage alone. If cover slack breaks that comparison,
check the exact grouped weights or refine the cover there.

## 6. Shards and arithmetic check

Shard first on q and i. Split the long sum further at key
boundaries, keeping every descending sweep intact. For the short
sum split on ranges of group ids after gathering coefficients.
Return **unrounded** packed sums by h and column from each
piece. Add the pieces at fixed i and type before applying §5.3.
Keep sparse zeros implicit. In the long sweep a row with
unchanged best can share its vector with the previous row.
Use literal intermediate totals and prove equalities to these
by kernel reduction in separate declarations so a later check
does not unfold the computation of earlier totals.

My independent arithmetic replay compared all 4,368 scalar
outputs of the 208-point calculation against
[EarlySieve.sieve](scripts/Uniform2754WorkerThreeEarlySieve.py).
They agreed exactly. To check the inputs I compared all 156,364
column coefficients of the 33,900 low rows in BinsData0 through
BinsData28 with bins(i) by (i,m,η,low,column). They agree and
their sum has bit length 220. For the short side I expanded the
3,100 profiles and 15,582 groups of
[ColGroups](../../src/Uniform2752InteriorBandSieveColGroups.lean).
Adding the 40,945 weight leaves by (i,sorted profile set,column)
gives 32,429 entries and agrees exactly with completions() before
applying any load-dependent demand. These are source checks,
independent of the proof obligations above.

For sizing, the prototype visited 664,197 nonzero-mask level
formulas over all 25 loads, did 558,009 packed maxima with two
nonzero operands and 3,642,909 scalar weight multiply-adds on
packed vectors, followed by 26,032 nonzero payment vectors.
At q=28 alone the corresponding counts are 96,903, 62,688,
382,630 and 1,468, with 13 lanes. These figures assume shared
terms and grouping the short menus as in §5. They count
arithmetic work, excluding data access and proof reduction.
The largest grid word has 21,504 bits. The main risk to test
in the kernel is repeated unfolding of a shared level vector.
A useful first test is one (q=28,i) shard, splitting on m if
needed. No Lean timing or memory claim follows from the replay.
