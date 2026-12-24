# A price for the incomplete late events

**Paper result, 24 December.** This handles all 622 partial
terms of [Deep §2](Uniform2754WorkerThreeDeep.md) by a positive
expansion. The resulting upper bill is **16,701,147 ticks**,
with 16,701,078 through j = 32 and 69 at j = 33. At the same
prefix moments the complete terms in Deep §5 cost at most
59,560,822 ticks. This leaves 250,180,741 for the remaining
2,176 complete cells under the example early, ordered and
terminal assumptions of Deep. The proof here is on paper.
The [Python driver](scripts/Uniform2754WorkerThreePartial.py)
and [C++ side calculation](scripts/Uniform2754WorkerThreePartial.cpp)
check the finite inequalities and evaluate the proposed bound.

Source names and line numbers refer to public main at
`ee113a28c82b35999ca111387cd6ee0c3fd856c2`. In citations,
L/, S/, E/ and O/ stand for `Uniform2754ChainLateProof`,
`Uniform2754HighSource`, `Uniform2754HighEndpoint` and
`Uniform2754HighSourceOrbit`. A/ stands for `Alias29`.

## 1. Statement and inputs

Fix width index k, 29 ≤ n ≤ 77 and 26 ≤ j ≤ 33. Write
t = j+1, t₀ = t+11, N = 2048, W = N+1, u = Load.unitCap k,
and ℓ = 2n/N. The group multiplier is T w with T = 2²⁰
and w the weight in Deep §2. Use the same tickets, population,
weights and dates for all terms.

Let A_d be `Full.censusRow` for 0 ≤ d ≤ n. It already contains u.
By E/CensusRow 27–45 and L/Census 13–23,

    A_d = Σ_π c_π v_π(d),     c_π = Full.census π,                  (1)
    v_π(d) = d! [X^d] (1+8X)^b (1+4X)^c
                       (1+2X)^(a−b−c) (1+X)^(n−a) / N^d.

Here π = (a,b,c) is the recent/high/mid profile.
L/Profile 16–25 gives this coefficient by induction.
S/Top 42–54 makes degreeScale one throughout. Use
0 ≤ a ≤ n, 0 ≤ b ≤ 3, 0 ≤ c ≤ 1 and b+c ≤ a.
In [Prefix fold §6](Uniform2754WorkerThreePrefixFold.md) the same
profile has coordinates (a,h,z)=(a,b,c), and Vπ=v_π. Its integer
numerator N[π] satisfies

    0 ≤ c_π ≤ u · N[π] / 2^256.

Here N[π] denotes the prefix integer, distinct from N=2048.
The grid L/Grid 38–41 admits a<b+c. Such an entry has N[π]=0
by the compatibility test, hence c_π=0. One can omit it from
(1). Replacing a by b+c also preserves every rate by L/Profile
16–17. Merging this zero mass at (b+c,b,c) has the same effect.
The factor u is already included in c_π.

For a set S of projected size labels, let B_S be the complete
review tariff from E/ClassEightReview 220–269, linear in A.

    B_S(X) = ℓ Σ_{c=0..2, d=0..n, s=min(11,c+d)∈S}
                   M[c,d] · (2 if s=11 else 1) · X_d / 1024^c.     (2)

M is the exact marker table, checked by `Uniform2754WorkerThreeDeep.markers`
against `Uniform2754HighEndpointMarkers`. By `classReviewCell`
with `massCensus`, the actual sum of complete pieces on S is at
most B_S(A). Write F(X) for (8) below. I prove

    occurrenceCost (partialAt j 11) k n ≤ F(A),                    (3)
    occurrenceCost (partialAt j 11) k n ≤ Σ_π c_π F(v_π).          (4)

For each of the 622 groups use [Prefix fold (2)](Uniform2754WorkerThreePrefixFold.md),
which gives **A_d ≤ u x_d** simultaneously for all d. The
calculation uses (3), monotonicity and homogeneity with this
single vector x. The partial bill in ticks is bounded by

    Σ_{k,n,j} ⌈T w u F(x)⌉.

The caps and weights here are the same as for the complete
charges in Deep §4. In particular there is one factor u. The
profile form (4) is another valid choice. The numerical result
uses no profile-specific optimization and no comparison to a
previous complete tariff.

## 2. First appearances and the target leaf

Work in `firstFrame`, with the missing sibling at coordinate zero
at time t. In this orientation one step sends x to 2x plus a fair
bit, modulo W. Fix the target ticket and a region in
`Full.regions`. By L/Population 10–32 and E/CensusRow 38–45 this
gives a product history on the n helper tickets. Use a union bound
over regions covering `prior`. Overlap is harmless. Within a
region of positive probability each helper retains independent
fair bits after its own exposure time. Indeed `Wide.draw` in
S/Directions 11–45 is a bijection to owner, 46 directions and
rank. `Exposed` in S/Exposure 11–26 is invariance under replacement
of the remaining directions. Prescribing a site preserves exposure
from that time onward. Drop zero-mass histories.

A prescribed primary marker at generation i = 0,…,10 uses site
1024+x with 0 ≤ x ≤ 2^i. At secondary generations the sites will
be prescribed at times ≥ t₀. At any first use of helper a, charge
`v.unit a` for its prescribed point. There is one possible
twofold exception. Here are the details.

* For a ∈ U, the region condition is unequal owner, exposed from
  time zero by `Wide.owner`. Apply `pointAfter` (S/Exposure 42–48).
  For any helper first used at a secondary site use the same
  theorem, since the exposure is no later than t and at least 11
  directions intervene. This gives ≤ 1/N even at date 45.
* For a ∈ C the start at t is the target at offset one. Its
  interval [2^i,2^(i+1)) avoids the primary band until i = 10,
  when a point has probability at most 2/N.
* For a ∈ R let r be its release, e = t−r, d its oriented offset
  at release, |d| ≤ 4. Write f = `dated t r d`, namely
  min(baseFee · priorFee, 2^max(0,11−e)) from S/Fees 5–10
  and L/Dated 10,34–35. The point price is f/N.
  When e+i ≥ 11 apply `pointAfter` again. Otherwise the helper
  hits any reachable point with probability at most 1/B,
  B = 2^(e+i). In release coordinates its interval is
  [d B,(d+1) B). By S/Frame 25–49 the sibling at time t has
  coordinate h−1 for some 1 ≤ h < 2^e if e > 0, and h = 0
  if e = 0. So test the circular intersection with
  [a,a+2^i], a = (h−1)2^i + 1024. This is equivalent to

      (a−d B) mod W < B   or   (d B−a) mod W ≤ 2^i.

  Whenever B f < N, the 66,448 tests in `check_geometry` leave
  just (e,d,i) = (0,1,9), once per date j. It has B = 512,
  f = 2. By `Population.unique` only the inner helper can incur
  it. Pay a global factor 2 once, independent of the number of
  first uses.

For any ordered list of d distinct first uses, sum the product
of their unit prices over injections into the n helpers.
This is `orderedCost` and vanishes for d > n. Multiply by the
history probability to get `Population.mass` (E/ClassEightReview
49–54). The twofold exception remains outside that mass.
For (3) the sum of these masses, averaged over targets with u,
is ≤ A_d by `Full.massCensus`. For (4) do it within each profile.
Specifically use `Reserve.price` (L/Reserve 23–35) with
`leave v (exactSnapshot v).keep` and `Snapshot.rates`.
Cancel the common 2 in `Population.price` and the reserve bound.
The multiplier on the right is exactly the history probability
times `leave.cost` included in `regionWeight`. This yields
c_π v_π(d) after summing and averaging. Omitting that reserve
would require a stronger estimate.

There is also a **target** factor ℓ. For a fixed helper bucket,
enlarge the partial event to `prior` together with the necessary
geometric conditions in §§3–4, dropping the terminal Guard.
Take the conditions on actual occupied sites, before any
history cover. They see the target only through the first frame.
L/First 11–22 and `frame_eq` in L/Exterior 12–16 make the enlargement
exposed from t. The actual event includes Guard by `deepAt` and
regularity, as in `afterLeaf`. Apply L/Leaf 13–17, then interchange
the two finite averages in `occurrenceCost` (A/ContactsPartition
15–19). This order permits the region cover to depend on the
target without requiring it to be target-exposed.

## 3. From an uncovered interval to a necessary area

At depth 11 a primary marker (i,x) covers the intersection of
[0,N) with [(2x−1)s,(2x+1)s), s = 2^(10−i). Use all occupied
markers, with an arbitrary choice of a witness helper for each
(A/ContactsFrontier 8–12). By S/Partition 13–16 and A/ContactsDeepSplit 30–40 a partial
event leaves an uncovered interval. Choose a longest one
[y,y+L), L ≥ 1. Every one of its L sites is joined and unvisited
at t₀ by `firstCone`, hence open. The support at this depth
and all gap lengths use integer half-open intervals.

For r remaining steps and a contiguous window of w ≤ W sites
let K(r,w) bound the number joined. Use

    K(0,w) = min(w,n),
    K(r,w) = min(w,(r+1)n, floor((n+K(r−1,2w))/2))   for r>0,     (5)

omitting the last term for w > 1024. Terminal joined sites are
visited. Globally, both children of a joined site are joined
next or sent now (A/ContactsRepair 42–46). Each child has at
most two incoming oriented pairs and there are at most n sent
sites. Thus the global bound increases by at most n per backward
step. Locally the 2w child positions are distinct when w ≤ 1024,
so twice the number joined is ≤ n plus the number joined in the
child window. This is A/WaveLocal 36–48. These facts prove (5)
also when r = 1. Test windows from w = 1 up to the first width
with K(34−j,w) < w. An all-open gap contains every shorter
width, so L is below that first failure. The code checks the
failure exists and uses every length up to the resulting bound.

Use the left endpoint of the gap as new origin at t₀. Translation
preserves the orientation, as in O/FirstPhysical 103–112.
Put H = min(34−j,10−⌈log₂ L⌉), M = L 2^H ≤ 1024, and set
V = 0 if t₀+H = 46 and K(34−j−H,M) otherwise.
For d = 0,…,H−1 the secondary slots have coordinates
1024+x, 0 ≤ x ≤ L 2^d, at date t₀+d in this frame.
Give the two ends area 2^(−d−1), the other slots 2^−d.

**Necessary inequality.** The total area of occupied slots is
at least L−V/2^H. Indeed A/CoverRoots 30–40 applied to the L
open roots puts every depth-H position either under an occupied
slot or at another open site. There are at most V open sites,
since at the terminal date joining means visiting. A slot covers
at most 2^H times its area in positions, by O/FirstPhysical
22–59. Also one can assign *distinct* helpers to all occupied
slots by `assignSlots` there at 61–76. Its hypotheses are L > 0
and M ≤ 1024. The later `constrained` theorem has a smaller n
range and is unnecessary.

## 4. Paying for repeated helpers

For each occupied primary site retain its generation and column,
forgetting its choice of witness. Delete markers as long as
the longest uncovered interval still has length ≤ L. Since the
original gap remains uncovered it stays exactly [y,y+L). The
remaining intervals have strictly increasing left and right
ends in spatial order, since a contained interval is redundant.
In particular there is at most one marker at each extreme of
the whole segment. When charging the event, sum over all possible
witnesses for the retained markers. Their distinctness is **not**
assumed.

**Primary returns.** From (i,x) at a later primary generation h
the helper is uniform on the consecutive residues in

    [(2x−1)r/2,(2x+1)r/2),      r = 2^(h−i),

since 2·1024 ≡ −1 modulo W. This misses the band
[1024,1024+2^h] for h < 10. For h = 10 only x = 0 or x = 2^i
can hit it. The destination column lies at the opposite edge,
at distance D < r/2 from that edge. Each possible destination
point costs 1/r. The inequalities follow by taking the extreme
endpoints, reducing negative coordinates by adding W.
`check_geometry` also checks all 22,506 continuations.
No label can appear at three primary markers. Because at most
one earlier marker was retained at each extreme, a return
destination determines the source in a fixed primary list.

Write p > 0 for a first-use price, eventually the program's
integer price divided by 1000. Give earlier extreme markers the
multiplier max(1,24/s), s = 2^(10−i), and give a last-generation
marker at distance D = min(x,1024−x) the additional return price

    a_D = 1/max(24,2·2^bitlength(D))   for D < 512, else 0,          (6)

with bitlength(0) = 0. For a return s = r and
2·2^bitlength(D) ≤ r. The source multiplier times a_D pays at
least 1/r. Use the product of p at ordinary markers and p+a_D
at last-generation markers, with all source multipliers. Each
realizable return pattern is paid by its subset of destinations.
Impossible choices and unused multipliers only enlarge this
positive upper bound. The earlier helper's first appearance
still costs p. The justification for replacing each first use
by p, with a single prefactor, is below.

**Secondary returns.** Choose λ ≥ 1 and give slot q of area α_q
the bonus g_q = λ^α_q − 1. By §3 the indicator of the necessary
area event is at most

    λ^(−L+V/2^H) ∏_q (1+g_q [q occupied]).                           (7)

Expand over subsets of slots. Use the injection from §3 to
sum over distinct helpers witnessing the selected slots.
The possibilities at a selected slot are a new helper or the
return of a primary helper. In the latter case use its **last**
primary marker m. Conditional on the fixed earlier occurrences
of this helper and its history, the probability of the slot is
P_m(q), computed from that last marker. This follows by independence
of the remaining bits. If the conditioning event is impossible
its contribution is zero.

A primary marker (i,x) has full interval [a,b) in §3, before
clipping. In the secondary frame at generation d the continuation
is uniform, counting multiplicity, over the integers

    [(a−y)2^d,(b−y)2^d) modulo W.

Indeed its 11−i+d fresh bits give exactly (b−a)2^d equally
likely continuations. Count the occurrences of the prescribed
residue 1024+x′ and divide by that length. This formula includes
both edges even when the primary interval crossed an endpoint.

**One prefactor.** For a fixed primary list with return pattern,
a fixed set of secondary slots and a fixed partial matching to
last markers, order the distinct new labels by their first uses,
breaking ties by coordinate. No helper identity is fixed yet.
For each injection the product-history estimate of §2 applies.
All conditional return factors just computed depend on the sites
and matching alone. Thus summing injections and then the covered
histories gives the degree-d coefficient at d first uses, times
the return factors and the global 2. Use X = A for (3), or work
within each profile and use X = v_π with the outside c_π for (4).
For this length put

    D_p(X) = max_{0≤d≤n} X_d / p^d.

Use X_d ≤ D_p(X) p^d once on the combined first uses, including
the ones in the secondary forest. Terms with more than n first
uses contribute zero and can then be added at the same positive
price. This argument sums the injections before taking the
maximum. In particular it does not try to bound a sum of maxima
by the maximum of the sum.

Now pay all new secondary choices by B = ∏_q (1+p g_q).
Matching a particular slot to the last marker m instead replaces
its whole factor by P_m(q) g_q. After dividing by B, summing
over matchings costs at most the product, over primary markers, of

    G_m = 1 + Σ_q P_m(q) g_q/(1+p g_q).

Indeed distinct matched slots allow the indicated cancellation.
The product also allows collisions, use of a superseded marker
and matches that do not occur. All terms are nonnegative.
We may add to this sum the same bonuses and formal continuation
counts for d < 10−⌈log₂ L⌉ beyond the horizon H. No real paths
past time 46 are needed. B and the power in (7) still use only
the H actual generations.

## 5. Evaluating the primary lists

For fixed L,p,λ and gap start y, use weight G_m times the
primary price in §4. Split the minimal list at the gap.
The left side has last right endpoint y, with the empty side
allowed at y = 0. Reflect the right side to a left problem with
y′ = N−L−y. Reflection takes column x to 2^i−x and the full
interval [a,b) to [N−b,N−a). In continuation coordinates it
takes a relative integer z to L 2^d−1−z. Thus 1024+x′ goes
to 1024+(L 2^d−x′) modulo W. Both area and G are unchanged.
There is no independence assumption on the two sides. Their
prices factor only after handling repeated helpers in §4.

On a left side a right endpoint b in 1,…,N−L specifies its
tile uniquely. Write s for its lowest set bit. Then
i = 10−log₂ s, x = (b/s−1)/2, a = b−2s. Use max(0,a)
for covering, and the original a for the continuation count.
Let F_b = max(0,a−L). For the first tile one needs F_b = 0.
Otherwise the previous endpoint r must satisfy F_b ≤ r < b,
and the endpoint before r must be < F_b, counting the left
boundary as zero. Indeed deleting the previous tile must make
a gap strictly longer than L. This is why the pruning above
kept a common maximum gap bound throughout.

Let T_y(b,h) sum weights of admissible lists ending at b with
previous endpoint ≤ h, 0 ≤ h < b. Use zero for h < F_b.
If F_b = 0 use the tile weight τ_b alone. Otherwise use

    T_y(b,h) = τ_b Σ_{r=F_b..h} T_y(r,F_b−1).
    P(0) = 1,     P(y) = T_y(y,y−1)   for y > 0.

The y dependence of the weights matters. These rules count
every necessary side, possibly admitting extra ones. The fixed
price for length L is

    C(L,p,λ) = λ^(−L+V/2^H) B Σ_{y=0..N−L} P(y) P(N−L−y).

Summing the union bound of §§2–4 proves (3),(4) with

    F(X) = 2 ℓ Σ_L min_{p,λ} D_p(X) C(L,p,λ).                      (8)

The sum runs over the lengths from (5). For every length take
a minimum over any fixed nonempty finite menu. For (3) make
one choice per length across all histories. For (4) make one
per length **within each profile**. Both hold separately because
the bound for each length and each indicated population holds
for every menu entry. The minimum, sums and maximum preserve
monotonicity and homogeneity for nonnegative X.

## 6. Integer evaluation and reproduction

`menu` lists pairs (P,z) with p = P/1000 and
λ = (1+z/2^64)^(2^64). There are 926 length/pair choices.
Only 486 are needed in the shorter run, which keeps three
pairs for L > 8. This changes (8) by restricting its minimum.
Each pair works by itself.

* `powers` computes intervals for λ^(1/2^i), i = 0,…,10.
  Start from the exact base and square, flooring the low end
  and ceiling the high end to multiples of 2⁻¹⁹². In `scale`
  multiply the upper factors 1+p g for every interior and end
  slot and divide by a lower bound for
  (λ^(1/2^H))^(M−V). This is B times the prefactor in (7).
  Both powers use multiplication rounded in the stated direction.
* The input line to C++ is L, P and eleven integer bonuses,
  each 2³² times an upper bound on g/(1+p g), rounded up.
  This ratio increases in g. In `gains`, split the interval of
  continuations into whole turns plus one possibly wrapping arc.
  `all` counts all slot hits, `both` just the two extreme columns.
  Charge the interior bonus for the former less the latter and
  the half-area bonus for the latter. Divide by the full number
  of continuations, rounded up separately at each generation.
  Marker fees and products with the resulting G are rounded up
  to multiples of 2⁻³² as well.
* `Dyadic` stores m·2^e with 2^62 ≤ m < 2^63 or zero.
  Each discarded positive remainder increases the retained
  integer by one. For addition, a mantissa shifted by 63 places
  or more rounds to one. The aligned sum is ≤ 2^64−2. For
  multiplication the full product is < 2^126 and ≥ 2^124 for
  nonzero factors, so a shift by 62 or 63 followed by upward
  normalization suffices. The input bounds keep hit numerators
  ≤ 2^20·2^42 = 2^62. There are at most ten secondary levels.
  Before conversion to a dyadic number a marker weight is
  between 2^−10 and 2^18. The 128-bit intermediate products
  cover the fee, bonus and weight conversions. Along a side
  there are at most N weight multiplications and at most N²
  additions on any path through the recurrence, so even one
  bit of growth per addition and 19 per multiplication, then
  the product of two sides and their sum, fit a signed 32-bit
  exponent. The smallest positive path is ≥ 2^(−10N) per side.
* The C++ reply is L, P, m, e for the **unscaled** sum of the
  two-side products. Python multiplies by `scale` and rounds
  C up at 1536 fractional bits. `direct` rounds D_p up at
  192. All subsequent products, sums, maxima and minima are
  exact rational or integer operations. The common ℓ is
  included once in each partial price.

### Reproduce the bill

From this directory use Python 3.11+, a C++17 compiler supporting
unsigned 128-bit integers and, for new prefixes, Boost headers.
The first command checks the geometry, small examples and
accounting inputs. The second runs the full calculation from
source, including the 814 prefixes. The third uses those
transcripts with a smaller menu. Use new paths for outputs.

```sh
python3 -IB scripts/Uniform2754WorkerThreePartial.py --audit-only
python3 -IB scripts/Uniform2754WorkerThreePartial.py --save-rows "$HOME/partial-rows" --save-sides "$HOME/partial-sides"
python3 -IB scripts/Uniform2754WorkerThreePartial.py --short --rows "$HOME/partial-rows"
```

If Deep has already produced the row folder, use `--rows` and
its path instead of `--save-rows`. Similarly `--sides` reuses
a file from `--save-sides` for the **same menu**. The checks
include the combined prefix digest in Deep §6 and the following
side digests for L, P, z, m and e, one record per line.

* Full menu `3adb98e4b557611700e978d4d881a70b1f266571ed091a24fcf8287f059b4ad0`.
* Short menu `4d9c3e1c4274b5aecb7527aeb19a89ce468be45d4846d8c081fcda9c3f83804a`.

The optional `--detail FILE` uses the layout in Deep §6.
The full combined price is 76,261,969 ticks with detail SHA-256
`02f98b677cc0a761873d0a92cca99def40e2616dbdd963b0200a3bd6d5765f88`.
The short menu costs three extra ticks. It gives 76,261,972,
with digest
`487dff690dce30da9c3745847e5fcf255eb0baedc5a6b3ed7d861e11543b3b24`.

**Referee checks.** Verify the first appearance bound and the
unique exception of §2 on the same histories. Check the choice
of a longest gap, the minimality used in the side recurrence,
the assignment to distinct secondary slots and the exponent of
the reserve multiplier. In particular, keep the full leave cost
when passing to the profile expression. The arithmetic audit
independently counts hits at every shift in four examples.
It enumerates 19,383 short paths directly from tile columns,
recomputes the fixed-point products exactly, and tests the upper
direction of the dyadic calculation. Neither a test case nor the
budget arithmetic supplies the remaining inputs of Deep §2.
