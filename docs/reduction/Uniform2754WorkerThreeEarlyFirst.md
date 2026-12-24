# An early first slot with an incompletely covered sibling

**Paper argument, unrefereed.** This is the low-load part of
[the early sum](Uniform2754WorkerThreeEarly.md). It works directly
with `First` on a regular draw. The key observation is that cells
outside the marker intervals at depth nine cannot all be treated
as free. Those still open are live. Their descendants must fit
in the known-site bounds after paying for sends. The locations
of the gaps matter because the descendants can wrap around the
ring and coincide.

## 1. Statement and notation

Use the uniform labelled ticket law and B=2048 of
[Sites](Uniform2754WorkerThreeEarlySites.md). For widths u in
{16,32,64}, loads 29 through 45 and the corresponding width index
κ, set

    E_j = { (a,x) | deepAt j κ q a x },     E = ⋃_(j=0)^25 E_j.

These are disjoint by `First`. Section 9 proves
`Pr[E] ≤ S(u,q)+B₀`, the value returned by `low` in the
[driver](scripts/Uniform2754WorkerThreeEarly.py). S(u,q) pays for
histories outside the count limits. B₀ pays the remainder. We use
the matching expansion in Sites §4 and the elimination lemma in
[Sweep](Uniform2754WorkerThreeEarlySweep.md) §4. In §§3–4 S by
itself denotes a set of markers and T=26 is a divisor for outgoing
charges. Neither is a unit conversion.

The four parts of the low-load calculation are the
[interval counts](scripts/Uniform2754WorkerThreeEarlySieve.py)
(Sieve), [reachability](scripts/Uniform2754WorkerThreeEarlyArcs.py)
(Arcs), [date prices](scripts/Uniform2754WorkerThreeEarlyPrices.py)
(Prices) and [block operators](scripts/Uniform2754WorkerThreeEarlyBlocks.py)
(Blocks). The supporting files for Sites and Sweep are linked there.

## 2. First sibling and images of gaps

Write B=2048, with positions modulo 2049. Dates are indexed from
zero. At slot t the target sits at `w_t` and takes bit `b_t`. A
center resolves the slot if it diverges or follows and its rank
digit is at least the target digit. Write `C_t` for existence of
such a center. Other relevant positions are

    A_t = w_t + 1024 + b_t,
    D_t = w_t + 1024 + (1−b_t),
    O_(t+1) = w_(t+1) + 1024 + (if b_t=0 then 2 else −1).

An opposite bit at A gives an arrival to the target at t+1.
By Sites Claim 1, every slot before j without `C_t` requires D or O. At j we require `¬C_j`
and charge the first sibling as below. Each later slot without
`C_t` requires D, O or coverage below the sibling's outer child.
The last case is handled in §5. We allow one later slot to be free
in the collision case of §3.

Reflect coordinates when needed, complementing turns, to make
`b_j=1` and the first missing sibling the left child. This is the
orientation of `firstFrame` in `Alias29ContactsDeepSplit`. We use this
reflection for displacements. At age i from the
sibling, on date `j+1+i`, a marker at x is a helper at coordinate
`1024+x` in the frame advanced from the sibling with zero turns,
`0≤x≤2^i`. By `Alias29ContactsUncovered.covers` its interval at
depth h>i is

    [(2x−1)·2^(h−i−1), (2x+1)·2^(h−i−1)) ∩ [0,2^h).

A cell is a unit half-open interval with integer endpoints.

Both age-zero endpoints together would give `Immediate`, so
they cannot both be present. The formula for covers uses the
oriented frame. No uniformity of reflected starting owners is needed.
Support and off-center bounds use the original owner interval.

### Lemma 1. Cells that must be covered

Choose S from the occupied markers of ages zero through five,
preserving their union. Let G be the set of depth-nine cell
indices outside this union and R=|G|. Let X be the subset of G
covered by markers of ages six through eight, including endpoints.
For h=2,…,6 put

    M_h(G) = |{ (2^h x+t) mod 2049 : x∈G, 0≤t<2^h }|,
    C_h(q) = max_(0≤j≤25) K_(j+10+h) + q (2^h−1).

Then

    |X| ≥ max_(2≤h≤6) ⌈(M_h(G)−C_h(q))/2^h⌉.                 (1)

Here K is the deterministic known-site count of Sites §2.
For h=2 there is no overlap since 4·512=2048<2049. This gives
the simpler bound `|X| ≥ R−⌊C_2(q)/4⌋`.

**Proof.** By
[`firstCone`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsDeepSplit.lean#L30-L38),
a depth-nine cell of G outside X is an open site at date j+10.
Indeed any blocker has age less than nine and the union of the
large markers was preserved. The open site is Joined with remaining
height 46−(j+10). The orientation at later dates translates the
image, or reverses its order and complements the descendant turns.
These operations preserve its cardinality. The largest date used
is 25+10+6=41.

For each of those open sites extend all possible words of h turns.
Along such a word, either the final site is Joined or some step
takes the [Sent alternative](../../src/Alias29ContactsRepair.lean)
when unfolding Joined, lines 41–46. This counts the single
opposite turn per helper. A count of all adjacent pairs would
lose this property. At step i there are at most q sent sites
at that date, giving at most
`q·2^(h−i)` possible final sites. Summing from i=1 to h costs
at most `q(2^h−1)`. Put s=j+10+h. By the definition of
[`known p s`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29WaveDemand.lean#L9),
membership of a site y is exactly `Joined p (46−s) s y`.
Thus the Joined alternatives have at most K_s final
sites by Sites §2. This argument bounds the union even
when paths meet. The remaining starting cells in X can add at
most `2^h |X|` sites. Thus `M_h(G)≤C_h(q)+2^h |X|`, which
gives (1).

We also use distinctness. Through age eight, distinct occupied
marker sites in this frame use distinct helper labels by
[`FrameOf.oneMark` and `injectiveMarks`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ee113a28c82b35999ca111387cd6ee0c3fd856c2/src/Alias29ContactsMarkDistinct.lean).
That result allows age nine. We make no assertion about continuing
this distinctness to age ten. ∎

## 3. Large intervals, small intervals and shared positions

Use the depth-nine frame. Take any inclusion-minimal subset S of
occupied ages 0,…,5 preserving their union. Write m=|S|. Let a
and z be the ages of the far endpoint x=0 and the near endpoint
x=2^i in S respectively, using −1 for absence. Let η count absent
endpoints, and write R=4g for the number of cells outside S.
All large interval boundaries are multiples of four.

### Enumeration

Order S by left endpoint. Both endpoints must strictly increase,
since otherwise one interval contains another. If a third interval
starts no later than the end of the first, the middle interval is
redundant. Conversely these tests give every member a private
cell, including the first and last. They also characterize the
empty set and singletons with the pair and triple tests vacuous.
Forbid the two age-zero endpoints together. Count by the record

    (m,g,a,z,min(2, earliest age)),

using 2 for the last field of the empty set. `Sieve.minimal`
appends an arc after the previous two ends and subtracts the
overlap when measuring the union. The recurrence gives
29,073 nonempty count entries with 9,727,949,421,136 sets in total
and m≤33. These are counts of
possible subsets before testing costs.

Split out the complete triples, `m=3, g=0`. The
three choices have `(a,z)=(0,1),(1,0),(1,1)` with the age-one
central interval. All other sets use the second calculation,
including complete covers with more than three markers. A draw
can have more than one minimal representation. One suffices for
pointwise coverage, and the bound sums over all representations.

### A positive tail polynomial

Consider remaining markers of ages 6,7,8. Discard both endpoints
at all three ages. Their union within the remaining cells has size
at most 4η since they nest at each end. Give a retained site x
weight `w_x` equal to the number of its cells outside S. Each
weight is at most 8, and at each age the intervals partition the
cells before the endpoints are removed. Hence

    Σ w_x ≤ 3R,       Σ w_x X_x ≥ c

where the second sum uses the occupancy indicators. For m≤5
and g≤36 take c equal to the right side of (1) minus 4η.
For all other sets use `c=4g−⌊C_2(q)/4⌋−4η`. The bound on
the occupied sum follows by taking the union of what remains
after discarding endpoints. Distinct occupied sites
there and in S require distinct labels, so `c>8(q−m)` is impossible.

For `0≤k≤q−m` with `k=0` or `c>8(k−1)`, multiply the S monomial
by the following nonnegative polynomial, using 1 when k=0.

    Σ_(x1,…,xk distinct) ∏_(d=0)^(k−1) [w_(x[d+1]) X_(x[d+1]) / (c−8d)]

The sum is over ordered lists. After d choices of occupied sites,
the remaining occupied weight is at least c−8d. Induction backwards
in the list length shows that the multiplier is at least one.
The choice of k in §4 is made from the record and deterministic
prices. It does not depend on which small sites occur.

### Equal missing lengths with different images

At q=29 the five C_h are 289, 405, 637, 1101 and 2029.
Consider the following two lists of (age, index) pairs.

    (3,0) (3,1) (4,4) (3,3) (0,1)
    (3,0) (4,1) (4,2) (2,1) (0,1)

Both have record (5,16,3,0,0), with R=64 and η=0. The simpler
h=2 test gives −8 in both cases. In four-cell units the first
list leaves [24,28), [36,40) and [56,64). The second leaves
[48,64). These are interval possibilities before asking which
ones the physical history realizes.

| Gaps | M₂ | M₃ | M₄ | M₅ | M₆ | Required c |
|---|---:|---:|---:|---:|---:|---:|
| Three intervals | 256 | 512 | 768 | 1,535 | 2,049 | 14 |
| One interval | 256 | 512 | 1,024 | 2,048 | 2,049 | 30 |

The first maximum comes from ⌈(512−405)/8⌉. In the second
case, all 2,048 descendants at h=5 remain distinct and
⌈(2,048−1,101)/32⌉ gives the stronger requirement. Using 30
for every set with this record would be unjustified.

### Collisions with the later schedule

**Lemma 1a (near site).** For fixed S, freeing at most one
resolution test suffices to remove all shared contacts unless
the near site is A. In that case prescribe its arrival or exit
bit once. Which contact occurs depends only on z and the
target turns.

**Proof.**

At date `s=j+1+i` with i≤8, subtract the common 1024 from contact
positions and use the frame from j. First markers lie in
`[0,2^i]` and later contacts in `[2^i,2^(i+1)]`. This includes
A, D, O and every later X by the interval in Sites §3.
Only the near boundary can be shared. At most one selected first
marker is there, since all small endpoints were omitted.

For a near age z, read the z+1 oriented target turns starting at
j+1. If the first one occurs at f, numbered from 1, make slot
`j+f` free. Continue to record the actual center runs, arrivals
and resolution tests at that slot. Only its charge for missing
resolution is omitted. For `f≤z−1` the shared site can be the
boundary of that slot's X interval, for f=z it is O and for
f=z+1 it is D. No other contact needs that site.

Indeed with the next i+1 bits given by an integer v, put
`u′=2^i+⌊v/2⌋`. The A and D coordinates are `u′+(v mod 2)`
and `u′+1−(v mod 2)`. For i≥1 the O coordinate is
`u′+(2 if u′ even else −1)`. For slot j+t, `1≤t<i`, set
`L=2^(i−t−1)`. Its X interval is

    4L⌊u′/(4L)⌋ + 3L(1−(⌊u′/(2L)⌋ mod 2)) + [0,L].

It contains the boundary only when the leading target bits
after j are zeros up to the one at t. These assignments also
follow by enumerating the 1,022 words in `Arcs.overlaps`.

If all z+1 bits are zero, the near site is A at j+z+1.
Prescribe the first marker's bit there. One choice forces an
arrival with a run starting on the following date. The other
gives an immediate exit on that date. Each pays a half. In both
cases the site was already priced in S. Ordinary arrivals at
this A are additional distinct labels. When there is no near
marker the schedule is unchanged.

At a fixed z the charges in §4 are uniform in the target bits.
The case weights are therefore `2^−f` for each free slot and
`2^(−z−2)` each for the compulsory arrival and immediate exit.
Here the bit average is in the original product law, before any
conditioning on occurrence of a particular marker. The union
bound first sums over S with fixed z, so selecting S on a draw
does not bias these weights. ∎

## 4. Paying first markers that supply later labels

This section gives a bound for one first root with any prescribed
set of outgoing heads, after eliminating earlier roots. All costs
are in numerator units over B unless a probability is displayed.
A nonhead first site, in date order with d earlier first sites,
costs at most `(r−d)/B` after including incoming allowances. Use
r equal to the ceiling of the largest full site numerator in
`j+1,…,j+9`, stopping at j+2 for the triple branch. The deduction
for d is proved in §6. The price for m+k sites before outgoing
charges is bounded by

    P = (r)_(m+k) / B^(m+k) · (3R)^k / ∏_(d<k)(c−8d),

where `(r)_b` is the falling factorial. The fraction following
the power of B is 1 when k=0. For the triple branch use m=3,k=0.

### Outgoing geometry

A positive matching edge at lag d≤10 from a released site has
excess numerator `2^(11−d)−1` when it can reach the destination.
It has zero excess otherwise. By the nine-turn separation of
Sites §§3–4 no first site can supply a positive
ordinary edge earlier than j+10. A guard destination is at 44,
at least j+19. The last first site is at j+9. Thus only dates
`s=j+n` for `10≤n≤19` matter.

Fix the destination, subtracting the same advanced origin from
all coordinates at that date. A first marker of age i has
`d=n−1−i` and can reach the interval

    (2x−1)·2^(d−1) + [0,2^d)     modulo 2049.

At n=10 an ordinary destination lies in [1536,2048] in this
frame. Its origin is in the target half of the ten-turn block
and its coordinate adds 1024. The first marker's possible
successors are below 768 before reduction. Only x=0 can wrap
into the required region. For n≥11 we allow every residue.

Separate the endpoints and interior ages 1,2 as **direct**
donors. For a triple all donors are direct. Otherwise multiply
the excess of a far endpoint by `min(1,13/(2^(i+2)−1))` and
a near endpoint by `min(1,7/(2^(i+1)−1))`. Divide the S price
by both factors, using 1 for an absent endpoint. Each endpoint
can supply at most one edge, so this pays for every selection,
including the case of no such edge. The resulting multiplier is

    σ(a,z) = max(13,2^(a+2)−1) · max(7,2^(z+1)−1) / 91.

After deleting all other sites, the direct subset still has a
private cell per member and satisfies the tests of §3. For each
date, `Arcs.direct` maximizes the sum of discounted reachable
excesses over these subsets and over the allowed destination
residues. It suffices to group residues with identical incident
site lists. There are 479 possible direct subsets, including the
empty one. Complete triples use their separate three patterns
and no discount. The maxima `d_n` are zero beyond this table.

| n | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Triple | 7 | 4 | 2 | 0 | 0 | 0 | 0 |
| Other | 13 | 10 | 7564/1143 | 1601/381 | 1708/1143 | 244/381 | 244/1143 |

**Derivation of the seven columns.** Set L=2^(n−1). On the
unreduced line the reachable interval of (i,x) has center
x L/2^i and radius L/2^(i+1), closed on the left and open on
the right. Discard i<n−11. Put

    vᵢ = 2^(12+i−n)−1.

Before discount this is its excess. There is at most one
endpoint on each side. The only other direct sites are the
age-one center and the three age-two interiors. For n≥12
the largest discounted excess at **each** endpoint is at i=5.
Indeed the undiscounted sequence increases. In the discounted
part compare `(A y−1)/(D y−1)` at successive y=2^i, where
A=2^(12−n) and D=4 or 2. Cross multiplication gives a
nonnegative difference since D≥A. Taking the minimum with
the undiscounted price preserves monotonicity. The joint
endpoint cap at n≥12 is therefore

    (2^(17−n)−1) (13/127 + 7/63)
      = (2^(17−n)−1) · 244/1143,             12≤n≤16.

Here are the possible overlaps. All numerical intervals below
are half-open, on the integer residues modulo 2049.

* **n=10.** Only a far endpoint can reach the allowed residues,
  as shown above. The far cap is 13, attained at i=2. A triple
  reaches at most age one and pays 7 there.
* **n=11.** All lifted intervals fit in [−512,1536), of length
  less than 2049, so a residue has at most one lift. Outside
  [0,1024) it sees at most one endpoint. Inside, three incident
  intervals would violate the private-cell test of §3 after
  scaling back to depth nine. At most one incident site can
  have age ≥2. Indeed the age-two intervals partition the
  range, and older endpoint intervals nest in the two end
  intervals of that partition. Their prices are at most 7.
  The other site costs at most 3. The age-one middle and
  age-two x=3 attain 10 at residue 700. For triples, the
  same-age intervals are disjoint, giving at most 3+1.
  The age-zero far and age-one middle attain 4 at 256 in
  the pattern with near age one.
* **n=12.** The age-one interior [512,1536) meets neither
  endpoint family. All three age-two interiors lie in
  [256,1792), disjoint from both endpoint families of age
  ≥2 after reduction. Thus in the presence of an interior
  the price is at most 3+1+1. Without one the endpoint cap
  gives 7564/1143. For triples just age one remains. Both
  endpoints can hit, giving 2.
* **n=13.** The age-two interiors cost one each. Reducing
  [512,1536), [1536,2560) and [2560,3584) gives multiplicity
  two exactly on [512,1535), never three. Endpoints are
  centered at 0 and −2 with radius at most 512, so none
  hits that double interval. The bound is the larger of 2
  and `1 + 15 · 244/1143 = 1601/381`.
* **n=14,15,16.** Only the endpoint cap remains. At 17 even
  age five has lag above ten. Triples have no eligible sites
  after n=12.

For n≥12 through 16 both age-five endpoints hit residue
2048. Their centers modulo 2049 are 0 and −2^(n−12) and
the radii are 2^(n−7). At n=13 also take age two, x=2.
Each of these direct subsets has private cells. The far
examples at n=10 use the same residue. At n=10 and 12 a
triple with both endpoints of age one works. This supplies
witnesses for the maxima over the allowed direct subsets.
The argument only needs their upper bounds.

All remaining donors are interior sites of ages 3,…,8. Define

    ρ_10 = 0,
    ρ_n = 2^max(n−12,0) · (2^(20−n)−1) / 511   for 11≤n≤19.

For each fixed age i and destination, the sum of excesses over
all possible interior x is at most `(2^(i+1)−1)ρ_n`. Indeed
the intervals for successive x are disjoint before reduction and
their total length is less than `2^(n−1)`. At most
`2^max(n−12,0)` can hit one residue. For `d≤10` the ratio of
the excess to `2^(i+1)−1` is largest at i=8, giving the second
factor. Lags beyond ten have zero excess. `Arcs.interior` also
checks all of these counts directly.

### Lemma 2. Simultaneous outgoing bound

Fix the near age z (including −1), the target, the rest of the
schedule and a set of heads paid from the first root. At this
stage a head requires its listed site and date. Which actual
first site supplies it remains to be summed. Give every chosen
edge its excess over B. The total on this root and these edges
is at most

    H_z · ∏_heads [(d_n + Tρ_n) / B],     T=26,

with n determined by each head's date. For a triple omit
`Tρ_n`. The prices `H_z` are computed below. Any T>0 works
in the argument if we recompute those prices with T and use
the same T in §7. Each remaining donor contributes one divisor T
here and one multiplier T at its head. The numerical bounds in
this note use 26 throughout. No assertion that successive
occupations of a label are independent is used.

**Proof.** Split the heads according to direct or remaining
donors. For any fixed S and small list the sum over direct
assignments is bounded by the product of `d_n` after the above
change of price. Dropping distinctness among **discounted**
direct assignments in this upper sum is allowed only after
using the one-edge restriction to justify σ. On the direct-only
triple branch this proves the formula with H equal to P times
the number of triples for z still supported.

Let h be the number of remaining heads and fix i of these to
use large interior sites of ages 3,…,5. Write l=h−i for those
using the ordered small list. We divide out `Tρ_n` per head,
omitting terms having zero eligible excess. There are
`binom(i+l,i)` choices of the i heads.

For fixed S, inject the l heads into k ordered places in
`(k)_l` ways. Each other place costs at most 3R in weight sum.
For a prescribed place the weight times the reachable excess
summed over the three ages is at most

    Σ_(a=6)^8 2^(9−a) · (2^(a+1)−1)ρ_n ≤ 3·1024 ρ_n.

This follows from the individual interval lengths, even before
restricting them to the residual area. In the sums of weights
we may now allow repetitions, keeping the falling price that
was established for the original distinct sites. Thus multiply
P by

    (k)_l · (1024/(R T))^l.

This is zero for l>k, one for l=0. R=0 only requires k=0.

Now delete the i prescribed large interior donors from S in the
order of their named heads. The remnant still satisfies the
large-set tests, has the same a,z and earliest age capped at two,
and has size m−i. Its gap g′ in four-cell units is at least i
since every deleted member had a private unit. If D is the sum
of deleted interval lengths in those units, then

    g ≥ max(0,g′−D).

The remnant, the ordered ages and the ordered positions recover
S and the assignments uniquely. For final sets with m>5 or g>36,
fix the remnant and ages. Use
the largest permissible value of the small-list expression
including P over all g satisfying this lower bound in this
part of the partition, for final m and η. When i=0 use g=g′ exactly. Summing over possible erased
positions now costs at most `(2^(age+1)−1)/T` per head by the
interior estimate, even if different erased sites would conflict.
Their lengths in grid units are 16, 8 and 4 for ages 3, 4 and 5.
Consequently the multiplicity to use for total D is

    [X^D] (15 X^16 + 31 X^8 + 63 X^4)^i / T^i,

where D≥128 can be grouped at 128. No permutation denominator
appears. The heads are named. This is `Sieve.erasures` and
`bins`, times the remnant count and σ.

For **m≤5 and g≤36**, with the three full triples still excluded,
keep the actual remnant intervals. For each remnant and multiset
of deleted ages, list all possible completions S in this part.
With i named heads, ages of multiplicities `b_3,b_4,b_5` can
be ordered in `i!/(b_3! b_4! b_5!)` ways. Fix one such order.
Before summing over the coordinates of the erased sites, take
the maximum of the small-list expression including P over all
these completions, for the current i,l. Every feasible assignment
has one such completion. The price and k for it were chosen using
that completion's own gap image in (1). After the maximum, summing
the remaining nonnegative excess factors independently over the
positions at each age gives the same product bound as above,

    ∏_(erased ages a) (2^(a+1)−1) / T^i.

Multiply by the number of age orders. No additional factor for
the number of completions is needed. Given the remnant and the
sites assigned to the named heads, the full set S is recovered.
This is also why the i=0 term uses its own exact shape. The two
parts of the calculation are split by **final** S. A remnant can
occur in both calculations, with a different set of allowed
completions in each. Even if a relaxation lets the same final S
enter both maxima, each maximum still bounds every completion
assigned to its part. Adding the two nonnegative bounds can
then increase the price but preserves the inequality.

For each fixed h sum over i and all remnants and lengths with
the binomial factor above. Take the largest such price for z
over h. This is a common bound for every set of h heads. The
cardinality h refers only to the remaining donors, after the
direct split. Expanding the product of sums over direct and
remaining heads proves the assertion. ∎

### Checking the gap calculation

`short_sets` traverses increasing left endpoints as in §3.
Its state contains the last interval, the preceding right endpoint,
the indicator of having used an age-zero site, and the number of
further intervals allowed. Stopping leaves the final uncovered
suffix. Extending adds precisely the newly passed uncovered length,
plus the optimum from the new state. Induction on the remaining
number proves that `best` computes the minimum possible additional
gap. Only branches with total minimum over 36 are cut off. The
resulting counts agree field by field with `minimal` restricted
to m≤5 and g≤36. There are 42,806 such sets, of which 42,803
remain after the separate triple calculation.

A gap [l,u) in four-cell units gives the integer interval
`[l·2^(h+2),u·2^(h+2))` before reduction. `block` returns all
2049 bits for lengths at least 2049. Otherwise it reduces the
start and folds the possible overflow once. `images` takes the
union by OR and counts set bits. The h=2 result is checked against
16g. In `completions` the endpoint and earliest fields are
unchanged by deleting interior sites of ages three or more.
`menus` merges only identical sets of triples (m,g,c) at fixed i
and keeps separate weights for the endpoint and earliest fields.
Taking the maximum over such a set gives the same result even
when several completions yield the same triple. `add_short`
performs this maximum at each required order before applying the
summed weight. The coarse calculation uses `bins` with its
completions restricted to the other part of the partition.

### Computing the maximum

`Sieve.gaps` groups the §3 records by m and η after removing
the complete triples. Either endpoint orientation is allowed.
For each retained gap g with m≤q, `small` discards the case
c>8(q−m). The remaining k are a consecutive interval starting
at 0. If c≤0, in particular if R=0, only k=0 is used and no
division by R occurs.

For c>0 put x=1024/(RT). Write P_k for the price P of §4
using k small markers. Before including any erased large sites
let M_k be the largest small-list multiplier, namely

    M_k = max_(0≤l≤k) (k)_l x^l.

The empty list gives M₀=1. Splitting off the first factor
of each nonempty list gives M_(k+1)=max(1,(k+1)x M_k).
If (k+1)x≤1, then M_k=1 since every earlier factor is at
most one. Otherwise M_k≥1 and the second term wins. Hence
M_(k+1)/M_k=max(1,(k+1)x). Adding a place also multiplies
P_k by (r−m−k)·3R/(B(c−8k)), directly from the ordered
polynomial. This ratio is nondecreasing across legal steps
by cross multiplication, since 8(r−m)≥8(q−m)≥c. Thus
P_k M_k has nondecreasing successive ratios. The first
minimizer is obtained by starting at k=0 and incrementing
while `k<q−m`, `8k<c` and

    (r−m−k)·3R / (B(c−8k)) · max(1,1024(k+1)/(RT)) < 1.

This proves the choice rule for the stated objective. The
choice is fixed for the record before any heads are named.
After including the erased sites we need only validity of
that choice, since the binomial factor can change the optimum.

Use separate bins for h=0,…,6. For h≥7, maximize over
`l≥max(0,7−i)` for each fixed record and i before summing over
i. This enlarges the answer. The successive l ratio including
the binomial factor is

    (i+l+1)(k−l)·1024 / ((l+1)RT).

It decreases, so `levels` can stop at the first ratio at most
one. Round each such value including P upward on the `2^−224`
grid, retaining exact integers for the erasure weights. For
each i, h bin, earliest-age field and z round up after summing
and dividing by `91·26^i`, separately for the two parts. Sum
over i and admissible earliest
ages before taking the maximum over the h bins. The admissible
field is at least `min(2,max(0,s₀−j−1))` where `s₀` is the
first supported date. Capping it at two only adds possibilities.
On the triple branch both ages must be supported if present,
and P is rounded up once per pattern. If `j<s₀−2` no triple
is possible. The other branch uses all 26 dates.

## 5. A smaller charge for later roots

For `j<t≤35` we use the outer child of Sites Claim 1, at date t+2.
Keep the same depth-eight markers as Sweep §2, omitting the two
age-seven endpoints at t=35. Write `c_t=coverage(q)[t]`.
The deterministic input is that the occupied intervals cover
at least `c_t` cells if the child is live. Indeed with K from
the cyclic words, `U≤min(256,K_(t+10)−1)` and
`2^l U≤K_(t+10+l)+q(2^l−1)` at legal extensions of length l
through depth eleven. Here U counts open depth-eight cells
before the two possible omissions. This is Sites §2. Omission loses at most two cells.

Thin the occupied set to its inclusion-maximal intervals. This
preserves the union and makes it an antichain. Retain the full
cost of overlapping intervals unless one contains the other.
For the eight weights the full counts are

| w | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| W(w) | 2 | 129 | 65 | 33 | 17 | 9 | 5 | 3 |

**Lemma 3.** In an antichain containing an interval of length r,
the number of available sites of weight `w≤r` can be bounded by

    N(w,r) = W(w)                         if w=r or w=1,
             W(w)−(r/w−1)                 otherwise.

For 2≤w<r, the interval boundaries of length r are on the w-grid.
There are r/w−1 strict interior multiples of w. Each is the
center of a weight-w site wholly inside the interval. These
sites are all excluded, proving the formula. Its use of the
full counts is safe even if a site was omitted before thinning.

### Positive polynomial

**Lemma 3a (thinning).** If the live child has the required
coverage, the polynomial below has value at least one on
the original indicators. Its monomials use at most four
distinct sites.

**Proof.**

We describe a polynomial in the actual marker indicators. Only
monomials forming antichains are included, and powers of the same
site are reduced by idempotence. A key K is the sorted multiset
of weights of the distinct sites of one monomial. Use the same
coefficient for every eligible monomial with a given K.

Start at `left=c_t`. At weights 128 and 64 in this order sum
over subsets of sites at that weight. Try counts from zero through
the smaller of the available count W and the remaining places in
a list of four, stopping after the first count sufficient for
`left`. Subtract the chosen weight sum and append the sites. If
`left≤0` or four sites have been chosen, give this product
coefficient 1 and stop the branch.

Otherwise choose an order d from zero through the remaining
number of places. Multiply this product by

    (Σ_(w_x≤32) w_x X_x / left)^d.

Use 1 for d=0. On expansion, a specific distinct small set J
has numerator equal to the weight sum of words of length d
using every member at least once. `Prices.onto` computes it
by inclusion-exclusion. Divide by `left^d`, cap at 1 and round
up to a multiple of `2^−80`. The distinction between small and
large weights separates all branch keys.

To see domination, work on the thinned occupied set. Choose all
its available large sites until the sufficient or length stop
occurs. If neither stop occurs the small weight sum is at least
`left`, so the power is at least one. All terms evaluated at
one here are antichains. Capping any coefficient that is used
and exceeds one already supplies one. Restoring all original
occupied sites only increases the polynomial. Every step
respects the remaining number of places, also after replacing
powers by single indicators. ∎

The choice of d affects cost only. For each d evaluate the
uncapped small terms with test price `(q+15)/B` per distinct
site. For a small multiset J use the product of
`binom(N(w,r),J_w)` with r the maximum weight already chosen
or the largest weight in J if none. The empty product is one.
Use the least minimizing d. The actual bound below recomputes
the price of the chosen polynomial from dated site prices.

### Prescribing outgoing sites

Let R be the maximum weight in a nonempty monomial K. For a
fixed list of distinct prescribed sites of weight multiset J,
the number of extensions to K is at most

    n(K,J) = ∏_w binom(N(w,R)−J_w, K_w−J_w).

To prove this choose the largest class first, including its
prescribed sites. After any such choice at most N sites of
each lesser class remain. In a feasible extension these include
the prescribed sites of that class. If any is unavailable the
count for that choice is zero. This proves the product bound
even when the prescribed sites constrain which largest sites
can be used. The empty monomial has one empty extension.

Suppose `p_w` bounds the incoming price, in probability units,
of a site of weight w. Define `V_J` by summing over K containing
J, multiplying the rounded coefficient by `n(K,J)` and by
`∏_w p_w^K_w`. Include the two alternative terms D and O
in `V_∅`, at their own dated prices. For the charge H and
donor weights α enforce

    V_∅ ≤ H,    V_J ≤ H ∏_(w in J) α_w    for nonempty J,
    p_D ≤ H α_D,    p_O ≤ H α_O.

There are no mixed monomials between D, O and X. Thus these are
exactly sufficient for the selected-site step of Sweep Lemma 1.
Section 7 specifies the rounding used to ensure the inequalities.

### Last roots

At `36≤t≤42` use the complete-cover polynomial in Sites §2. Use
`p=max_(t+2≤s≤45) P_s/B` and start at v=0. Iterate
`v ↦ p²+2pv+v²/p` exactly 44−t times. This follows by the
shared-inner-boundary argument in Sweep §5. In particular there
is at most one duplicate, so dividing by p once covers it for
0<p≤1. At t=43 use p for the single endpoint retained in Sites §2. Add the separate D and O prices. The late roots have
no outgoing edges, and their guard separation is unchanged.

## 6. Schedule domination and elimination

Here are the changes to the positive assignment argument. They
are needed because marginal probabilities for individual sites
would not justify taking products.

**Lemma 4.** Conditional on a fixed target owner and turns, the
schedules below dominate all the retained draws. For a fixed
choice of runs, their unresolved mask, first branch and near
case, the position cost after summing assignments is at most the
product of the indicated root and arrival prices, and the guard
continuation of §8. The initial-set, bit, word, case and ordering
weights must still be applied.

**Proof.**

1. Use the actual set of initial centers and record all consecutive
   center runs. A run either first diverges at turn d and releases
   at date d+1 at distance one, or reaches the guard. Every other
   run starts after an A arrival. These are all starts because the
   center has precisely two parents. On a given turn order the
   additional A arrivals with weight the reciprocal factorial of
   their count. A compulsory arrival from §3 is excluded from that
   list and starts a run in the same way. On an actual draw choose
   the small and large sites by the positive covering sums in §3.
   Choose a label witnessing each selected site. The possibility
   of more than one such choice only increases the bound.
2. Keep the resolution tests on the recorded runs. Require missing
   resolution at j. At each other unresolved slot request D or O,
   or for t>j the alternative X polynomial. Skip the request at a
   free slot. Before j, D or O suffices for the recorded witnesses
   by `First`. For a later slot where neither D nor O is present,
   use the live-root and complete-root arguments of §5. They
   still apply when additional sites are requested at other
   roots. At 44 use the distinct guard witnesses of Sites §5.
   The ordering factorials of actual sets of A arrivals and guard
   witnesses cancel the permutations. Erasing exclusions of
   additional visits enlarges the positive sum.
3. At equal dates the sites in distinct positive requests are
   separated by Sites §3 and Lemma 1a of this note, except repeated
   arrivals and guard positions where the labels are required distinct.
   A compulsory A is included just once. The date-44 and date-45
   omissions are exactly those in Sites §3. No tested guard column
   is used up to prescribe a position at 45. A released center
   cannot reach A again in the same four-turn block. Consequently
   ordinary rank weights factor by run inside each block with one
   common target word, and by independent words between blocks.
   The independent terminal column average is valid after bounding
   positions uniformly, as in Sites §5.
4. Sort contacts by date with a fixed order on ties. Use the
   records of Sites §4, holding a continuing prescription
   through its end and remembering a released label's last position.
   A fresh label is uniform at an off-center owner and a previously
   used one has independent fair unexposed bits after its record.
   In particular the calculation of a transition is on fixed
   positive prescriptions. Do not condition its distribution on
   the absence of other visits. Each prescribed bit after reaching
   the position contributes a separate half.

For clarity, we spell out the two deductions from the basic price.
Write `s₀=7,6,5` for widths 16,32,64 respectively. On the prefix
`s<s₀` no positive contact is possible. This follows from the
initial frame in Sweep §3 and also applies to every first marker,
since `1024+x` in that frame is translated by a descendant of the
starting owner with `0≤x≤2^s`. At supported dates define

    L_s = max(q, q B (⌈u·2^s/2049⌉−⌊2^s/2049⌋) / ((u−1)2^s)).

Use zero on the unsupported prefix. As in Sweep, `L_s/(Bq)`
bounds the basic part of each label, fresh or released. Split off
any excess above 1/B for a released label. If d specified labels
are unavailable at a contact, the sum of basic numerators is at
most `(q−d)L_s/q ≤ L_s−d`. A second reason for excluding the
same label earns no further deduction.

* At a first marker exclude the labels of its earlier
  first markers in list order. Distinctness follows from the
  last part of Lemma 1. Equivalently impose it in every schedule.
* At an additional A in a block with c entering centers and l
  earlier additional arrivals, exclude exactly those c+l labels.
  They are distinct in that block. A continuing run cannot
  arrive and an exit still has too small a displacement, by
  Sites §3. Earlier A on the same turn also require distinct
  labels. No deduction here is taken for the compulsory start.

Use no deduction on other contacts. Counts in these two rules
are part of the fixed list. They do not depend on which feasible
assignment of labels is used.

A positive lag d from a recorded position contributes no excess
for d≥11, by the consecutive-interval calculation of Sweep §3.
For d≤10 the excess numerator is at most `2^(11−d)−1` when
reachable. Release by a run gives the exit allowance of §7.
Keep other excesses as directed edges from the previous source
to the new contact. A site has at most one incoming and one
outgoing edge. A recorded arrival with prescribed bit is treated
by its subsequent run or exit. For each fixed matching the suffix
induction of Sites §4 uses the discounted basic bound plus
exit allowances at nonheads. At a head the source fixes the
label, and an incompatible last record gives zero. This argument
retains chains of successive reuses.

Eliminate roots oldest first with the remaining monomials and
matching fixed as in Sweep Lemma 1. Every ordinary destination
from a source root t is at least t+10. Every ordinary site of
root t≤35 is dated at most t+9. Both statements include the
first root. Indeed in a nine-turn frame every first position
has coordinate `1024+x` with x between zero and the frame length,
so the same displacement proof applies. No later root can supply
an edge to a root being removed. Guard heads stay until the end.

For t<j, use the D and O singleton bound of §7. At t=j use
Lemma 2. At `j<t≤35` use the selected-site inequalities of §5.
For the first root, incoming allowances from earlier eliminations
plus the basic bound at the successive sites are at most
`r,r−1,…` in numerator units as used in P. For any root, the
outgoing bounds hold for each prescribed set of heads and
include the weights of the root's sites. Expand the products
when adding those allowances to the bases of remaining nonheads.
Every such head set is included, with no need to identify the
true donors after this step. The A deduction is preserved
because it was subtracted from the base before adding allowances.
In particular, after replacing each arrival numerator by a
common block ceiling p, the product over m additional arrivals
is bounded by

    B^(−m) · ∏_(l=0)^(m−1) max(0,p−c−l).

If a factor
vanishes due to too many arrivals, the original trace could
not use that many distinct labels. Bit costs are separate.

A block flag can only remove donors at slots where all the
corresponding resolution tests succeeded. Those slots have no
monomials in the fixed schedule. The full prices used to value
roots and first markers can always retain all earlier donors.
We use the reduced allowances only at A and guard destinations,
which are never sources of such edges. This justifies using a
function of earlier flags there without changing the order of
elimination. The guard continuation then follows by the same
positive column averaging as in Sites §5. ∎

## 7. The forward prices

For reproducibility, the following is the specification of
`Prices.dated`. It runs once per width, load, exit bracket e,
first slot j and branch. Use units of `1/32` in the site
numerators P, `2^−25` for α and `2^−88` for unresolved charges
H. Round upwards unless a formula explicitly gives an integer.
The full site prices are independent of any realized target
or mask.

### Initial and exit allowances

Let a=2 at width 16 and zero otherwise. Add to `L_s` on
supported ordinary dates

    e · 1[s≥11] + a · 1[11≤s≤14].

Only exit lag ten can add excess, at most one per released
label. The relevant turns are through 34, with turns 0,…,3
in the wider first bracket. At a guard witness on date 44
replace the exit addition by 3e. Its possible exit lags are
9 and 10 from turns 34 and 33 in one block. The bracket is
defined in §8.

Also add the first allowances at `10≤n=s−j≤19` from Lemma 2,
using `d_n` on triples and `d_n+26ρ_n` otherwise. Include
one extra unit at each of n=12,13 for triples and n=12,…,17
otherwise. This pays for the separate immediate exit if the
compulsory A takes its non-arrival bit. Its exit date is j+z+2
and the only possible excess to an ordinary destination has
lag ten. It cannot reach the guard with excess. The alternative
compulsory arrival is included in the run counts. All additions
may be made before knowing the near age or the word case.
These allowances are zero before the first root is priced.

### Earlier D, O and X donors

Each root t=0,…,35 has a vector
`(α_D,α_O,α_1,α_2,…,α_128)`. Set the vector at j to zero
because its allowances are already included. Use zero outside
the specified range. For an ordinary destination s the D and
O increment from the vectors is

    α_D(s−10) + 3α_O(s−10) + α_O(s−11).

At a guard destination add `3α_D(s−9)+7α_O(s−9)` as well.
These are the separate lag bounds of Sweep §4.

For X use the same forms and the same graph as
`Rates.graph(guard)` in Sweep §4. In a layer n use the
eight X weights of the root at s−n. At the guard start with
the larger of the two lag-nine forms at each state. Otherwise
start at zero. Up to and including n=13 add the form on each
edge to its predecessor, as in `Rates.transfer`. Take the
maximum so far, then add a separate maximum over forms for
each n=14,…,19. The latter step relaxes simultaneous realizability
across these lags. All weights are nonnegative. Absent roots
contribute zero. This also covers a date before the usual first
supported donor if an overcounted post-j branch has early sites.

### Which vectors to include

The ordinary full P uses every vector already determined.
On reaching s=t+9 the vector at t and its unresolved price
can be computed from P through s, since no ordinary destination
from t is earlier than t+10.

* If t<j, use `m max(P_t,P_(t+1))/B` for H with m the number
  of supported dates among t,t+1. Give each supported singleton
  weight 1/m, giving an all-zero vector if m=0. At j insert
  the dummy H=1. The first-root cost is applied separately.
* For `j<t≤35` take `p_D=P_t/B, p_O=P_(t+1)/B`. For
  `w=2^i` let `p_w` be the larger price at t+9−i and t+10−i
  divided by B, using only t+9 for i=0. These are precisely
  the dates of the interior and endpoint types of this weight.
  Enlarge every one of these ten probabilities to at least 1/B.
  Use the prescription below for H and α.
* For `t≥36` use §5 with the full P. All site numerators
  entering these recurrences are checked to be below B.

### Lemma 5. Forward induction

The full P computed at each date dominates all incoming site
numerators before any label deduction in §6. The root charges
and selected-site weights through t=s−9 can be obtained after
processing date s. Here and below P denotes the value in
numerator units. The integer stored in `dated` is 32P.

**Proof.** Induct on s from 0 to 45. Absent roots are zero.
An unsupported date has no physical site of the required
kind. Otherwise begin with the fresh and used-label bound
and the exit allowances above. Every contributing ordinary
root has t≤s−10. For the first root, if s≥j+10, its price r
and all its allowances can already be determined from the
previous dates through j+9. No first-root allowance is used
earlier. For every other earlier root the induction hypothesis
supplies its vector. The D and O bounds add independently.
For X the state after each layer through 13 bounds the sum
on every suffix that reaches it. Indeed the predecessor
bound plus the form on the actual edge is among the new
values. Equal states have the same accumulated value. The next
layer was formed using every physical suffix, so merging those
values loses no edge. The maximum and then the separate later maxima bound every
complete suffix. This proves the claim for P after rounding
up. No later vector is read.

If 9≤s≤44, put t=s−9. For t<j, the H above bounds the sum of
the m supported singleton prices and H/m bounds each one
when m>0. When m=0 there is no witness. The dates of positive
support form a suffix, so the sole possible singleton when
m=1 is O. At j we make no second charge. For t>j an interior
site at age a has weight 2^(8−a) and date t+2+a. An endpoint
has weight 2^(7−a) on that date. Substitution gives the
dates used above, with no weight-one interior. Thus P through
s suffices for all ten types. Lemma 7 below proves the
selected-site inequalities for these inputs. At s=44 form
the ordinary P first, then the vector for t=35, then the
guard value, which can read t=s−9. After s=45 every price
for the final roots in §5 is available. ∎

### Lemma 6. Three flags

At the start of block b use a flag f in {0,…,7}. Bit d−1,
for 1≤d≤3, records that at least one slot t of block b−d with
`j<t≤35` lacked resolution by a center. Count even an
unresolved free slot. Use f for destinations at dates 4b through
4b+3 of the current block. These are A destinations at dates
0 through 43 for b=0,…,10 and just the guard at 44 for b=11.
For these destinations drop the vectors from the post-j slots
of any of the three preceding blocks whose bit is clear.
The resulting prices still dominate the required incoming sums.

**Proof.** Initially f=0. For the exact unresolved mask R
in block b, put

    y = 1[there is l in R with j<4b+l≤35],
    f′ = (2f+y) mod 8.

An induction on b gives the stated meaning of every bit,
including zeros for absent blocks. The actual R is retained
when a charge is set to one for a free slot. A cleared bit
therefore implies that none of the corresponding roots has
an outgoing monomial in the fixed schedule of Lemma 4. A
set bit may include roots that have no monomial. Keeping
their vectors increases or preserves the sum, since each
form and each subsequent maximum is monotone. Keep every
pre-j vector, the separate first allowance and all vectors
from older blocks. The full H and α calculations make no
such deletions. The only destinations using the smaller
sums are final recipients of these edges. A later exit from
an A run has its own exit allowance.

Between adjacent blocks the greatest difference of dates
is seven. For an A destination the minimum lag is ten, so
bit zero never matters. At s<j+11 no post-j root can pay
any A edge. At s=44 (block 11) blocks 10 and 9 have no
t≤35, and block 8 may contribute at lag nine. Thus the
four A lists have index ⌊f/2⌋, with representative flags
1,3,5,7. The guard has index ⌊f/4⌋, with flags 3 and 7.
Rounding its numerator first to a multiple of 1/32 and
then to an integer gives the same ceiling as a single
integer rounding. This proves the claim including the
boundary blocks. ∎

### Lemma 7. Selected prices H and α

For every ten-tuple of the enlarged probabilities in §7 the
following construction satisfies all four inequalities in §5.

Write `U=32`, `D=UB`, `W=2^80`, `E=2^25` and `L=2^20`.
Let `Y_i=D p_i` for each of the ten probabilities above.
The integer `h=WD⁴ V_∅` includes D and O. For a prescribed
multiset J of X sites let `v_J=WD⁴ V_J`. Specifically if c_K
is the integer coefficient in units of 1/W in §5, take

    v_J = Σ_(K⊇J) c_K D^(4−|K|) n(K,J) ∏_(w in K) Y_w
          + 1[J=∅] (Y_D+Y_O)WD³,       h=v_∅.

Use

    t_w = Y_w · (1,2,4,8,17,42,76,250)_w

in increasing weight order. Define `M_k` for k=1,…,4 as the
maximum of `⌈v_J/∏_(w in J)t_w⌉` over J of length k, using
zero if none. Take f to be the maximum over k of the least
positive integer with `f^k h ≥ M_k (EL)^k`. Set

    H   = ⌈2^88 h / (WD⁴)⌉ / 2^88,
    α_w = ⌈t_w f/L⌉ / E,
    α_i = ⌈Y_i EWD³/h⌉ / E                  for i=D,O.

**Proof.** Each term in the sum is its term of §5 multiplied
by WD⁴. The prescribed sites are fixed. In particular two
different prescribed sites of weight 128 do not incur a
factor of two for a choice of ordering. Only the remaining
sites have to be chosen. D and O are disjoint alternatives
in the polynomial and cannot extend a nonempty J.

The enlargement gives Y_i≥32, so h and every t_w are
positive. The eight shape multipliers can be any positive
integers for this proof. For k≥1 the least f for order k is
the least positive kth root rounded up of
⌈M_k (EL)^k/h⌉. For a positive integer input z,
`Prices.root` starts with 0 and
`2^⌈bit_length(z)/k⌉` bracketing the answer. Bisection
maintains that the lower endpoint fails and the upper
one succeeds, and reduces the distance until it is one.
For zero the routine returns one. Thus taking the maximum
gives the simultaneous inequalities.

For |J|=k>0 the definitions now give

    WD⁴ H ∏_(w in J) α_w ≥ h (f/(EL))^k ∏_(w in J) t_w
                         ≥ M_k ∏_(w in J) t_w ≥ v_J.

For J empty, WD⁴ H≥h by the ceiling. For i=D,O the product
of h/(WD⁴) and Y_i WD³/h equals Y_i/D, so rounding both
factors up preserves the desired inequality. ∎

For example at u=16, q=29, e=1 on the triple branch with
j=5, the first later root t=6 has coverage 206. Its D date
is unsupported, so the floor of 32 on the Y values matters.
In the order D,O,1,2,4,8,16,32,64,128 the inputs and outputs are

    Y = (32,990,1188,1188,1040,1055,1086,1086,990,990),
    2^88 H = 6866724232017032359354031,
    Eα = (738432,22845211,30289,60578,106062,215182,
          470697,1162899,1918277,6310122).

For the two prescribed 128 sites the sum gives
`v_J=5088970151049984558722739452268616089600`. The test
is `v_J E² ≤ (2^88 H) 2^56 · 6310122²` since WD⁴=2^144.

## 8. Positive word calculation and rounding

### Truncation and peaks

Keep at most 33 initial centers, 18 at date four, 12 at every
subsequent four-turn boundary through 44, and 14 arrivals
in each block including a possible compulsory arrival. Pay the
following spill once for the whole row.

    S(u,q) = binom(q,34)/u^34 + binom(q,19)/(16u)^19
            + 10 binom(q,13)/B^13 + 11 binom(q,15)/1024^15.

At fixed target the initial hit probability is 1/u and at
four it is `1/(16u)`. From eight on it is at most 1/B, by
the consecutive-owner interval bound before conditioning on
the initial center set. Each A requires a supported site and
one bit, so a specified label arrives in a given block with
probability at most `4/(2B)`. It cannot arrive twice there.
The subset union bounds use independent labels, without any
conditioning on the marks. The event outside the limits is paid separately before
expanding any retained schedule. One spill suffices for all dates,
branches and near cases.

In a block with c entering centers, m ordinary arrivals, b
compulsory arrivals (zero or one) and h survivors, exactly
`c+m+b−h` runs exit. Count the arriving runs even if they
start after the last turn. They then survive immediately.
The compulsory non-arrival case has b=0 and its separate exit
is already paid in §7. Use the first e in

    1, 2, 3, 5, 8, 13, 20, 33

such that exits in block zero are at most e+a, and exits
in blocks one through eight at most e, where a=2 at width 16
and zero otherwise. The last two blocks are unrestricted apart
from the permanent limits. The last e covers everything retained
because there are no arrivals in block zero and later there
are at most 18+14 runs. Only these first nine blocks supply
relevant exit allowances.

### Lemma 8. The word law

For fixed entering count, ordinary arrival count, compulsory
case and supported turns, the following law counts precisely
the survivor counts and unresolved masks in the word and run
part of the expanded schedule. The site prices enter only
after the mask counts have been obtained.

**Proof.**

For each block use the radix n and the four digits from
`Alias29Alphabet.lean` as in `EarlyWords.words`. The four books
have radices 255, 255, 1445 and 2025 and apply to blocks 0,
1, 2–7 and 8–10 respectively. For one target word let L(T)
count helper words having strictly smaller digits on every
turn of T. Number turns within the block from 0 to 3. For a run
starting at local date r and a mask M of required failures, let

    X_r = Σ_(r≤d<4, d∉M) 2^(3−d+r) L(M ∩ [r,d)),
    Y_r = 2^r L(M ∩ [r,4)),
    P_r(w) = X_r + Y_r w.

Dividing by 16n gives the single-run polynomial. Exiting at
turn d forces the previous following bits and the divergence,
which resolves at d. Surviving pays only the following bits
and records one power of w. Thus `P_4(w)=16n w`. Only masked
turns after entry and before divergence require a losing word.
In fact, of the 16 possible four bits, exactly 2^(3−d+r)
force the stated exit, and 2^r give survival. Unread bits in
this count have weight one after normalization. In particular
the arrival bit just before entry is handled separately.

Let I contain the supported arrival turns of this block. For
each c,m,b as above, sum over target words with multiplicity
the coefficient of `w^h` in

    P_0(w)^c (Σ_(l in I) P_(l+1)(w))^m F(w),

where F is 1 for b=0 and `P_(f+1)` for a compulsory arrival on
turn f. The latter is allowed only if f is supported. Take
`0≤m≤14−b`. Recover the exact unresolved mask R by summing
these counts over `M⊇R` with signs `(−1)^(|M|−|R|)`. The
resulting count is nonnegative. To see the extraction on a
single choice of runs and words, let U′ be its unresolved
set. A mask M contributes exactly when M⊆U′. The signed
sum vanishes if R is not contained in U′. Otherwise it is
the sum of (−1)^|T| over all subsets T of U′∖R, equal to one
if U′=R and zero otherwise. This also proves the four
successive subtractions of `Blocks.pack`. All cancellation
is done on integers.

For the product, first fix a **single** target word. The
run factors multiply because the helper words used within
the block belong to distinct labels by Lemma 4. A label
present again in a later block has a new independent rank
word there. Target averaging therefore has denominator n
once per block, even with multiple runs. In `coefficients`,
multiplying a current polynomial with coefficients v by
X+Yw sends v_h to X v_h + Y v_(h−1), with v_(−1)=0.
Induction first on m and then c gives the displayed product
from F. Degrees above the survivor cap cannot contribute
back to retained degrees, since all powers are nonnegative.
Divide by

    n (16n)^(c+m+b) (2B)^m m!.

The arrival expansion orders the m additional arrivals. Its
multinomial coefficients divided by m! leave the reciprocal
factorials per turn. Each ordinary A uses the separate bit
factor 1/2. The compulsory bit and compulsory position have
both been priced with the first root. This is why only m
appears in `(2B)^m`. In detail the coefficient for
turn counts m_l with sum m is m!/∏m_l!. The common
division by m! leaves exactly the factors 1/m_l! for
the ordered lists of Lemma 4. The compulsory run enters
through F, outside those lists. ∎

Round each resulting nonnegative entry upwards on `2^−320`
before introducing the block ceiling or filtering exits. These
are common enhanced entries for all caps. For the incoming
flag, let p be the integer ceiling of the largest applicable
A numerator on I, or zero when I is empty. Multiply by
`∏_(l<m) max(0,p−c−l)` as in Lemma 4. Sum the terms whose
exit counts fit. The use of a common p for all turns makes
the varying deductions independent of the order of the
arrival dates.

`Blocks.law` packs the 16 mask entries into separate 328-bit
fields. One unrounded entry is at most `4^m/((2B)^m m!)`
by removing all word and outcome constraints. The bound

    Σ_(m=0)^14 ⌈2^320 · 4^m / ((2B)^m m!)⌉ B^m < 2^328

is checked before using the fields. Thus no carries can move
mass between masks.

### Lemma 9. Operators, flags and guard

The backward product below sums every term of the enhanced
law at the chosen exit caps with its front coefficient and
its guard continuation, before rounding the backward values.

**Proof.**

Keep states (c,f) of center count and flags at block boundaries.
For each exact mask require j unresolved if it lies in this
block, then multiply by H for every unresolved slot other than
j and any free slot. For a free slot retain its actual resolution
test but replace H by one. Shift f left by one, append the bit
for this block as in §7 and take the result modulo eight.

More explicitly, index rows by (c,f) and columns by (h,f′).
An exact mask R with b compulsory arrivals and m ordinary
arrivals is included only for 0≤c+m+b−h≤cap. In
`Blocks.layer` this is the interval

    max(0,h−c−b) ≤ m ≤ min(14−b, cap+h−c−b),

intersected with the support of the law. Collect into two
sums according to the bit y of Lemma 6. The column has
f′=(2f+y) mod 8. The normal cost has denominator (2^88)^4
using the integer 2^88 for a factor of one. A free term
replaces just its designated factor by that integer even
when the normal cost vanishes. It leaves R, y and the
condition on j intact. A forced term instead changes the
run law and the exit test to b=1. A compulsory arrival at
an unsupported A is impossible. These rules explain the
two sums in `weighted` and the lookup in `through`. If the
column for y=1 is absent then there is no eligible turn
in the block and the corresponding weight is zero.

At 44 with c survivors and guard numerator g from the flags, use

    Z_g(c) = min(1, Σ_(d=0)^4 G(c,d) (g/B)^d / d!).

As in Sites §5, G averages the full mask union over target and
helper columns and sums over ordered offsets of d noncenters.
The four bits are those for `GuardS`, `GuardT` and the two
alternatives `GuardR ∨ GuardX bit`. A witness needs at most
one noncenter per missing bit. The sum over offsets already
includes their multiplicity. For each c and f it is also valid
to omit the guard requirement entirely, giving the minimum
with one. `EarlyWords.guardend` computes the OR counts in Sites §5.

Indeed, for each fixed remaining schedule with c survivors
and flag f one can either drop the terminal test before
expanding guard witnesses, or retain it and expand. The
first estimate gives the same earlier factors multiplied
by one. In the second, Lemmas 4 and 6 give g/B per extra
guard witness. The distinct labels and the common target
give the column denominator 1020^(1+c+d). The numerator
counts their joint full mask over the allowed offsets,
and 1/d! cancels the orders of the chosen set. Both
estimates apply to the same fixed runs with the same
earlier charges, so the smaller continuation is valid
separately at each state.

At each z distribute `H_z` according to §3. Every term is either
unchanged, changes one slot to free, or forces one arrival.
The unchanged coefficient includes z=−1 and each non-arrival
half. The common denominator is `2^224·128`. Thus the product
of blocks is a sum with at most one modified operator per term.
For clarity write `D_i` for the ordinary operator, `E_i` for
the sum of single modifications in block i with their coefficients,
and w for the unchanged coefficient. Working backwards, apply

    V_i = D_i V_(i+1),
    Z_i = D_i Z_(i+1) + E_i V_(i+1)

starting with the ordinary guard continuation and zero modified
continuation. At the block containing j+1 add `w V_i` to `Z_i`
using the same block product before rounding it to the next grid.
Propagate this combined continuation
alone through the earlier blocks. This is the linear expansion
of the cases, including all z with their different near ages.

To prove the recursion, take V at the end to be the guard
vector and Z to be zero. Induct backwards over blocks after
the one containing j+1. V is the sum with no change. In Z
the unique change is either later, giving D_i Z_(i+1), or
in this block, giving E_i V_(i+1). Every change occurs at
a date in [j+1,j+6], so at the block containing j+1 these
two possibilities and the default w V_i exhaust the
mixture. The bound z≤5 makes 128 a common denominator for
all the case weights of Lemma 1a. Thus the integer front
denominator is 2^231. Terms in D_i Z_(i+1) already have
their front weight. The implementation multiplies them by
this denominator before dividing the combined numerator.
In earlier blocks the only remaining operation is D_i.
This proves the identity by distributivity. ∎

### Lemma 10. Directed computation

The difference computed for one bracket dominates the
contribution of the retained schedules first admitted there.

**Proof.**

For the fixed e and first branch and j, evaluate the guard
and each block output on the `2^−200` grid. All operations after
the exact-mask transform have nonnegative coefficients. For
the upper computation take the e caps and round up. For the
lower computation take the previous caps but use the **same e
prices**, same H, same flags and same enhanced word law, rounding
down. Use zero for the first lower computation. Start the
averages at flag zero with initial center count c weighted by

    binom(q,c) (u−1)^(q−c) / u^q,    0≤c≤min(q,33).

The off-center denominator in §6 corresponds to conditioning
on a particular such set. The binomial accounts for the choice
of labels. To make the subtraction precise, fix one initial
count. Expand Lemma 9 with the e prices into a finite sum
over paths π, retaining the counts, exact masks and any
modification. Let W_e(π) include all the rounded prices and
the enhanced word coefficients but use exact products and
the rational guard vector. Write I_l(π) for the exit tests
at cap l including the width shift. Define I_prev=0 for
the first e. Otherwise I_prev≤I_e pointwise. Then

    Σ_π W_e(π) I_e(π) − Σ_π W_e(π) I_prev(π)
      = Σ_(π first admitted at e) W_e(π).

Indeed the two indicators differ precisely on that set.
All the enlargements preceding this identity are common to
the two terms. In particular the 2^−320 rounding is upward
in **both**, and the guard minimum and every flag lookup
are unchanged. On that subset the e exit allowances of §7
apply to the actual schedules. This argument makes no
comparison between prices chosen for different e.

By induction from the terminal vector, rounding up after
each block gives at least the first exact sum. Rounding
down gives at most the second. The induction holds also
for V and Z together because every matrix entry, addition
of a front term and division by a fixed denominator preserves
order. In the first bracket the subtrahend is simply zero.
Taking the difference and then the nonnegative initial
average proves the claim. ∎

Let B₀ be the sum of those directed differences over e, j and
both branches. The resulting price in probability units is S(u,q)+B₀.

## 9. Summing the physical event

**Lemma 11.** In the draw of §1, `Pr[E]≤S(u,q)+B₀`.

**Proof of the probability bound.** Reindex the q+1 tickets
in that average by `Reentry.draw k` in `Alias29ContactsDraw`.
As a product of equivalences it preserves the finite uniform
average. Use `sameDir` and `drawSite` through date 44 and
`sameEnd` for the terminal column. This is the law used in
§§2–8, including the target word shared by all runs of a
block. For a date-45 site use the column separation of
Sites §3. Its helper's column is never also tested
by the guard. Position bounds are uniform in the target
column, which may therefore be averaged at the end.

Let T be the event of meeting all permanent count limits
in §8 on the actual runs. The subset bounds there give
Pr[E∖T]≤Pr[¬T]≤S(u,q) once. On E_j∩T the regular event
provides Valid at every turn and the terminal Guard. First j
gives precisely the earlier alternatives and the exclusions
at j in §2. Finally `firstCone` supplies the live cells used
in Lemma 1, whether or not coverage is complete by depth eleven. For each such draw proceed as follows.

1. Use any inclusion-minimal S preserving the occupied union
   through age five. Lemma 1 gives the residual requirement
   for that S. The ordered polynomial in §3 has value at
   least one. Its terms belong either to the complete triples
   or to the other branch. The first supported date is
   s₀=7,6,5 respectively, so an excluded triple with j+2<s₀
   has no occupancy witness. The near split of Lemma 1a
   records the actual slot or bit. Its run list includes the
   compulsory arrival if present.
2. Keep the actual unresolved masks and apply the positive
   choices of Lemma 4, using Lemmas 3 and 3a at later live
   roots and §5 at final roots. Each actual witness has at
   least unit total weight in this expansion, including the
   sums over orders of additional arrivals and guard sets.
   Positivity permits summing over **all** choices of S.
   No disjointness among minimal covers or among label
   assignments is needed.
3. Assign the actual runs to their first exit bracket e.
   A compulsory arrival is a reclassification of one actual
   arrival, preserving the total number of arrivals and exits.
   The non-arrival case adds no center run. Hence this
   bracket is admissible and is detected by the exit tests
   of Lemma 9. With the masks, counts and case fixed, sum
   the label assignments by Lemma 4. Lemma 2 pays the first
   sites and Lemmas 5–7 supply every other site allowance.
   Average the independent block words by Lemma 8, the
   oriented near cases by Lemma 1a and the terminal columns
   by Lemma 9. The orientation conditions only on the bit
   at j. The subsequent fair target bits used by the near
   split have their original law after the uniform bounds
   on positions, with no conditioning on success of E_j.

More explicitly, for fixed j, branch and e let D⁺(c) and
D⁻(c) be the two integer backward outputs of Lemma 10 at
flag zero, with initial count c. With 0≤c≤min(q,33) this gives

    Pr[E∩T] = Σ_j Pr[E_j∩T]
      ≤ Σ_(j,branch,e) Σ_c binom(q,c)(u−1)^(q−c)
          · (D⁺(c)−D⁻(c)) / (u^q 2^200)
      = B₀.

The inequality is the positive expansion just described
followed by Lemma 10, including its initial average. Its
right side is exactly `Blocks.bracket` summed and divided
by `den` in `low`. Add the spill once to prove the claim. ∎
