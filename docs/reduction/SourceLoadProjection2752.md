# Reusing the three direct prefixes for all loads

The entire input to stage three for each width can be computed at
load 28 once. There is an exact natural projection from this batch to
every smaller load. It uses no division of a batch weight, including
an individual weight before grouping. This is a partial reduction of
[SourceSliceCertificate](../../src/SourceSliceCertificate2752.lean).

## The deletion factor

Write Q=28, q≤Q, Δ=Q−q and define

    C(q,S) = (q falling S) · (Q−S)!      if S≤q, else 0.

Here S is the sum of lit, one, two and three counts. Then C(q,0)=Q!
and for S≤Q, f≤Q−S,

    C(q,S+f) choose(Q−S,f) = C(q,S) choose(q−S,f).

For S>q or f>q−S the two sides vanish. Otherwise cancellation gives
q! (Q−S)! / (f! (q−S−f)!) on both sides. This proof also shows
C(q,S) choose(Q,S) = Q! choose(q,S).

## Exact claim

In FoldFees with the existing Marked, Batch, value and sliceThree
definitions, the target statement in Lean notation is

```lean
theorem three_project (k : Fin 3) (q : ℕ) (hq : q ≤ 28) (F : Marked → ℕ) :
    value (fun s => projection q s.base.size * F s) (sliceThree k 28) =
      Nat.factorial 28 * (Event.width k - 1)^(3*(28-q)) *
        value F (sliceThree k q)
```

Here projection is C above. The proof works for arbitrary price
functions, so no uniqueness of representatives in adaptive is needed.

At the root a positive i is chosen with weight choose(q,i) a^(q−i),
where a=u−1 and u=Event.width k. The state has S=i and the projection
identity above introduces Q! a^Δ. The dropped zero case is dropped at
both loads. After b=0,1,2 the input to the next stage is supported on
S≤q at load q. Just before each of b=0,1,2 the third age is empty.
Indeed the ages start empty, new age two is old age one, and new age
three is old age two less the chosen late count. The marks obey the
same assertion. The age-one mark is bounded by its age because the
true lane at full survival is zero. Thus the late count t is at most
old age two, including for a marked choice.

Fix all choices except the f free entrants in one such step. The
third-age choice is zero. The new lit plus new age one is old lit
plus f+t, so the new size is exactly S+f. The new state and both lane
weights at these fixed counts are independent of q. The restriction
f+t<26 and all mask tests are common. The only load-dependent
multiplier is

    choose(q−S,f) r^f d^(q−f)

with (r,d)=ratio k b. Use the deletion identity on the projected
large-load transition. If S≤q, all f>q−S disappear. For the survivors
extract d^Δ, leaving C(q,S) times the small-load transition.
If S>q both sides vanish, including the f=0 term. This proves the
intertwining identity for any continuation by summation, and hence
for any well-supported batch by linearity of value. One may use the
expanded ungrouped batch to establish support, since adaptive_eq
applies at each step to every continuation. The denominators are
1,a,a. Together with the root these give the displayed factor.
The argument permits arbitrary root-book entrant prices.

This projection cannot simply be iterated at b=3. For example an
input with only one third-age position, no marked positions and no
entrants can output the empty state. For Q=2,q=1 the input deletion
factor is 1 and the output factor is 2, violating the proposed
step identity for unit prices and unit rate. The size calculation
already fails independently of the actual table values.

## Pooling without division

Let a₀,a₁,a₂=15,31,63 and L=28! (a₀a₁a₂)^(3Δ). For each term
(k,i,j) of sliceStart take the load-28 batch of width k and weight
each element by

    poolWeight(t,k,i,j) (aᵢ aⱼ)^(3Δ) C(q,S).

Drop zero terms. The resulting start has valuation L times the
original start at q=t.val+1 by three_project. The four remaining
moves, both terminal mixes, the front and final costs are linear
in this valuation. To see this use expand_eq, adaptive_eq and
sum distributivity at each stage, leaving tariffs at their original
arguments. The resulting projectedZeroNat is L·zeroNat. Thus the
single comparison after projection uses

    projectedZeroNat · 2^512 ≤ L · directLimit(t) · directDen(t).

L is positive, giving equivalence in both directions. Walk checks
can be left unchanged. No per-load numerator literals enter.

## Cost gate

For each width this replaces 26 prefix expansions by one shared
expansion, provided the evaluation actually shares the large batch.
An alternative is to iterate the large batch once with a vector of
26 continuation values. Reducing 26 separate theorems with the same
expression would not guarantee sharing.

A dense upper count for the post-two states at Q is 236321 per
width. Sum (1+[x>0])(1+[y>0])(1+[z>0]) over k+x+y+z≤Q. The same
sum for q=3,…,28 is 1493661. The two earlier dense counts drop
from 8541 and 126269 to 841 and 16269. A first estimate for the
projection proof and consumer is 18–36 kB of new Lean. The last
dense output alone, at SourceLean's synthetic adaptive grouping
cost 54.1 ms per 64 items, projects to 599 seconds for three
widths even before fan-in, histogram arithmetic, projections and
suffixes. This is a planning estimate, not a measured kernel result.
The dense grouping route exceeds a reasonable share of the 1800 s
total. The projection is useful only with a cheaper way to construct
and evaluate these batches. The 26 direct and 69 Walk comparisons
remain open.
