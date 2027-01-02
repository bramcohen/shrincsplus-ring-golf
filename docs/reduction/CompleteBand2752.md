# Complete covers outside the triple case at 2,752 bytes

**Paper argument for checklist 2.1.4, pending independent review.**
The calculation uses the positive schedule comparison of
[Interior](Uniform2754WorkerThreeInterior.md) and
[InteriorFold](Uniform2754WorkerThreeInteriorFold.md). The change is at
the first miss. A complete cover provides stronger information about
the first ten ages than an arbitrary deep miss. We use that information
before pricing the later slots. The replay is exact integer and rational
arithmetic. The physical comparison remains a paper proof.

## 1. One inequality for the invoice

Let q run from 4 to 28, i = q−4, k = 0,1,2 and u = 16·2^k. Draw
q labelled helper tickets independently and uniformly, and one
independent uniform target ticket. Repeated tickets are allowed.
Write C(k,q) for the event

    ∃ j ∈ {1,…,27}, fullAt j ∧ ¬shape j 3.

The arguments k,q,helpers,target are understood on both predicates.
Put T = 2^20 and

    W(k,q) = T · 10^6 · Load.commonPrice k (q−1) · Load.unitCap k.

**Complete band lemma.** For every such q,

    Σ_k W(k,q) Pr[C(k,q)] ≤ completeTicks(q−4).                    (1)

Here and below the integer argument of a Fin index denotes its value.
The right side is the literal vector in
[CompleteInvoice](../../src/Uniform2754CompleteInvoice.lean).
The weight uses the original load, exactly as in
[Interior §1](Uniform2754WorkerThreeInterior.md#1-the-amount-to-be-bounded).

To see why this suffices, [fullAt](../../src/Alias29ContactsDeepSplit.lean)
includes deepAt. Two candidate dates are incompatible by First at the
earlier date. At one date, [shape 3](../../src/Uniform2754OrdinarySplit.lean)
implies short, and short implies fullAt. Splitting C by short gives
[minor](../../src/Uniform2754OutsideTripleResidualSplit.lean) and long,
disjointly. The [occurrence cost](../../src/Alias29ContactsPartition.lean)
has one unitCap factor. Expanding [served and cost](../../src/Uniform2754ChainRimPostLagLoad.lean)
therefore identifies the left side with T times
`cost otherRows (interiorLoad i)` for the actual
[otherRows](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean).
Dividing (1) by T, summing and using interiorCost and completeBudget
gives the complete field in
[PhysicalInvoiceFit](../../src/Uniform2754ChainPhysicalInvoiceFit.lean).
No size allocation or individual cell inequality is needed for that
field. This argument makes no claim about what each size costs.

## 2. Choose one complete trail

Fix a draw and a witnessing j. From minorWitness or longWitness take
one [Complete](../../src/Alias29CoverComplete.lean) trail of length b,
4 ≤ b ≤ q+2, at height eleven from the sibling at j+1. Existence is
enough. All bounds below sum over positive witnesses, so choosing
among several trails on a draw costs no independence assumption.

Use coordinates in depth-nine cells, retaining fractional endpoints.
Age i at integer x ∈ [0,2^i] gives the half-open interval of center
x·2^(9−i) and length 2^(9−i), clipped to [0,512). These are exactly
[the integer endpoints at height eleven](../../src/Alias29CoverBits.lean)
divided by four. The [trail rule](../../src/Alias29CoverTrail.lean)
starts at zero, ends at 512, strictly increases the right ends, and
puts each new left end between the penultimate right end (strict)
and the last right end (inclusive). Thus the left ends increase too.
Each interval has a private part, also after passing to any subset.
The two age-zero endpoints together would give Immediate at j,
contrary to deepAt.
The levels theorem gives i+2 ≤ b. For b ≤ 10,
[strictShape](../../src/Uniform2754OutsideTripleMajorGate.lean)
gives b < q. For b ≥ 11 the inequality b ≤ q+2 gives q ≥ 9.
Thus a trail of size ≥ 8 always requires q ≥ 9.

Separate b = 4,…,7 from b ≥ 8. These are classes of the chosen
witness, distinct from the short predicate in §1. A positive
sum may pay for a draw in both. For the second class let S be the sublist through age five, m its size, G its
uncovered set, R = |G| = 4g, and η the number of endpoints absent
from S. These are precisely the large-set tests in
[First §3](Uniform2754WorkerThreeEarlyFirst.md#3-large-intervals-small-intervals-and-shared-positions).
If g = 0 the trail has no other members, so m ≥ 8.
A private part of each retained member still exists, since
removing other intervals cannot cover that part. All retained endpoints
are on the grid of spacing four, so a private part contains at least
one whole grid cell. The empty S is allowed.
A near endpoint retained in S uses the same free slot or
compulsory bit rule as First, Lemma 1a. The first two age classes
of unsupported markers are removed as in Interior. Keeping extra
unsupported possibilities in the sum is harmless.

## 3. Why one discarded mark suffices at age nine

Use the reflected sibling frame of First, so the target is at 1 on
j+1. At age i the target has coordinate u′ ∈ [2^i,2^(i+1)−1].
First markers have coordinates 1024+x, 0 ≤ x ≤ 2^i. At age nine
we only request interior points, coordinates 1025,…,1535.
We need a statement about earlier *labels* as well as disjoint
positions on that date.

For i = 0,…,8 the later A,D,O,X contacts at j+1+i have coordinates
1024+y with 2^i ≤ y ≤ 2^(i+1). The same formula at i = 9 excludes
simultaneous contact with an interior first marker. The endpoint
2048 still lies in the frame modulo 2049. For d = 9−i ≥ 1 the
successors of 1024+y lie in

    2^d y − 2^(d−1) + [0,2^d)   modulo 2049.

If y < 2^(i+1) this lies in [0,1024). Thus the only possible
backward dependence on a later resolution request is at the
**upper** boundary y = 2^(i+1).

Reflect Lemma 1a, or use the following explicit test. For the first
i+1 oriented turns after j written as a binary integer v, set
u′ = 2^i + ⌊v/2⌋. A and D are u′ plus the last bit and its
complement, respectively. O is u′+2 for even u′ and u′−1 otherwise
when i ≥ 1. At distance t from j with 1 ≤ t < i, X spans

    4L⌊u′/(4L)⌋ + 3L(1−(⌊u′/(2L)⌋ mod 2)) + [0,L],
    L = 2^(i−t−1).

The upper endpoint is A if all bits are one. Otherwise let f be the
position of the first zero starting at one. The upper endpoint is D
when f = i+1, O when f = i and the outer X endpoint of slot j+f
when f < i. In particular every non-A upper request is from the
**same slot** across all these dates. That slot uses one of D, O,
or an X monomial. The possible X intervals at that outer endpoint
are nested, so an antichain monomial uses at most one of them.
Here an X request through j+9 has slot at most j+7 ≤ 34, within
[the antichain calculation](Uniform2754WorkerThreeEarlyFirst.md#positive-polynomial).
The replay tests all 2,046 words through age nine and the successor
inequality above.

A requested additional A enters a center run. At j+1 a center is
at 1. Even a divergence on turn j from a center has coordinate 0
there. At every subsequent date through j+10, a center or the
position reached when it diverges has the target prefix with a
possible change of its last bit. The descendants through j+10 of
such a divergence lie in [0,1024). The near endpoint's separate
immediate exit occurs after a string of zero turns and lands one
below the target in this frame, also with descendants in [0,1024).
Thus no such A or recent run exit supplies an interior age-nine
marker. An exit already present at j has lag ten and keeps the
ordinary exit allowance. This argument covers runs starting before j
as well as the compulsory arrival. It also justifies excluding the
surviving entrance centers from the new first requests.

Fix the later positive monomial and its actual witness labels on
the draw. Omit from the small list the age-nine mark, if any,
whose label witnesses that exceptional upper request. There is at
most one by [oneMark](../../src/Alias29ContactsMarkDistinct.lean).
This omission is made in the pointwise coverage argument. In the
sum we impose incompatibility of that label with the chosen age-nine
sites. We never condition the later bit law on which site was omitted.
All the earlier large and small first requests through age eight
retain the lower-boundary rule of First. In particular all first
labels through age nine are distinct, and we can price the first root
before later roots without a return edge to it.

## 4. Paying for the residual area

In the class b ≥ 8, give an interior site x of age i = 6,…,9
the weight

    w(x) = (16 − 8/L) · |I(x) ∩ G|,     L = 2^(9−i),

where I(x) is its interval. These weights are integers. Age nine has
half-cell endpoints and multiplier eight. The four maximal weights
are 120, 56, 24 and 8. At each age the intervals partition the line
up to endpoints, hence the total weight of all eligible sites is at
most (15+14+12+8)R = 49R.

**Demand.** The occupied interior sites remaining after §3 have total
weight at least

    c = max(0, 16R − 8(q+2−m) − 8 − 64η).                        (2)

Indeed the b−m other trail members cover G. Reserve eight units per
member. An age-ten interval has length at most one half and is fully
paid by this reserve. For each retained interior age 6,…,9 the
reserve and w together cover 16 times its intersection with G,
since that intersection has length at most L. The exceptional
age-nine interval has length at most one and needs at most eight
additional units. At most η remaining intervals are endpoints by
strict increase of the two ends. Each of these has length at most
four, so discarding them costs at most 64η extra. Using b ≤ q+2
proves (2), even if some age-ten labels repeat.

All m large markers and all the eligible small markers are distinct
in label by oneMark. Consequently m ≤ q and c ≤ 120(q−m).
For any k′ ≤ q−m with k′ = 0 or 120(k′−1) < c, use the polynomial
on ordered lists of k′ distinct small sites, with product of their
weights divided by

    ∏_{d<k′} (c−120d).

At a prefix of length d the remaining occupied weight is at least
c−120d, so its value on the draw is at least one. This is also true
for the empty list. It is legitimate to choose k′ from the geometry
and the root price before specifying outgoing heads. No age-ten
label is prescribed. On g = 0 only m ≥ 8 enters this class and
k′ = 0 suffices.

## 5. A simultaneous bound for any set of outgoing heads

Use the label matching expansion and the basic site price of
[Interior §4](Uniform2754WorkerThreeInterior.md#4-which-labels-can-be-subtracted).
Write B = 2048. For date s = j+10 the new first site has only
the basic part, exit allowance and earlier ordinary donors.
An earlier slot t < j uses D or O. Only O from t = j−1 can
have lag ≤ 10, and its coefficient is already included by
the ordinary transport at root distance eleven. The flag gate
is the same as for the other first sites. An edge from an earlier
first site is impossible by oneMark, and §3 rules out a returning
edge from any later slot. Hence this first-site rate omits the
first root's own outgoing allowance. Other sites on that same date
keep it. The price still uses the first block's incoming flag.

The first root can now request through a+13 where a = 4⌊j/4⌋.
Up to a+10 each entering center is either still a center or has
an exit at lag at most nine. For the added date in that range,
j = a and the argument of §3 applies. Beyond a+10 deduct only
centers surviving through a+4. Their earliest exit is a+5 and
its lag is at most eight. These labels also missed all earlier
first requests. Thus the two maxima defining r in Interior §4
still apply with the extended front. In order of date, earlier
first labels give distinct further deductions by oneMark.
Write (r)₊₍ₚ₎ for ∏_{l<p} max(0,r−l).

Let n be the destination date minus j. At lag d = n−1−i in
1,…,10 the possible excess numerator at a reachable head is
2^(11−d)−1. At n = 10 only wrapped far endpoints can reach
the ordinary destination interval [1536,2048]. For n ≥ 11
we allow all residues. There is no forward age-nine edge at n ≤ 10.
The guard can occur at n = 17,…,20 in this calculation. We include
every residue there too. The separate immediate exit has lag ten
at n = z+12 for near age z, and cannot have guard lag nine since
z ≤ 5 and 44−j ≥ 17.

### Short trails

Enumerate every full trail of size 4 through 7 with ages through
five. For each next interval require exactly the trail inequalities
in §2 and forbid a second age-zero endpoint. There are respectively
8, 27, 84 and 292 trails. Use the discount

    δ_i = min(1, 7/(2^(i+1)−1))

on an edge from an age-i site, and pay its reciprocal once in the
root product. Each contact donates at most once. At a fixed head
use the maximum sum of incident discounted excess numerators over
residues and over the allowed trails. This is `EarlyArcs.scan`,
using the reachable interval from §3 with y replaced by the
marker's x. This sum bounds each head's choices independently
after the one-donation argument. No age above five occurs,
so n > 16 has no such excess. Add one at n = 12,…,10+b_max
for the possible immediate exit.

For each near age z the coefficient is the sum over the supported
trails with that near age and b < q of

    (r)₊₍ᵦ₎ / B^b · ∏_{x in trail} 1/δ_age(x).

Use the first supported date of the given width. In the ordinary
short calculation the front through j+9 overestimates the required
dates. At width 16 and load 22 split into b = 4 and b = 5,…,7.
Recompute the head maxima in each part. Use fronts through j+3
and j+6 by levels. Each part uses the same six possible change
positions, with zero coefficients for unused positions.

### Long trails

Keep the endpoint and age-one and age-two direct donors and
their discounts from [First §4](Uniform2754WorkerThreeEarlyFirst.md#4-paying-first-markers-that-supply-later-labels).
For all remaining interior donors of ages 3,…,9 set

    ρ₁₀ = 0,
    ρₙ = 2^max(0,n−12) (2^(21−n)−1) / 1023   for 11 ≤ n ≤ 20.

At fixed age i and destination, summing incident excesses over
interior positions gives at most (2^(i+1)−1)ρₙ. Indeed their
successor intervals of length 2^d tile a subinterval of length at
most 2^(n−1), with multiplicity at most 2^max(0,n−12) after
reduction modulo 2049. For n ≥ 11 the ratio of excess to
2^(i+1)−1 is nondecreasing in i and is maximal at nine. The
replay also checks the incident counts directly. There is no
remaining edge beyond date j+20.

Use one allowance 26ρₙ per such head in addition to the direct
allowance. The first-root price before prescribing heads is

    P = (r)₊₍ₘ₊ₖ′₎ / B^(m+k′) · (49R)^k′ / ∏_{d<k′}(c−120d),

times the endpoint premium of First. For a prescribed small
place the sum of weights times reachable excess is at most

    Σ_{i=6}^9 (16−8/L_i) L_i (2^(i+1)−1) ρₙ ≤ 49 · 1024 ρₙ.

Thus the factor for l distinct prescribed small places is at
most (k′)_l (1024/(26R))^l after the allowances are taken out.
For R = 0 only l = 0 is used. This calculation keeps the falling
label deductions established on feasible lists before enlarging
the position sum. In particular age nine adds no new factor to
the ratio for a prescribed place.

For i large interior donors and l small donors include the
binomial choice of the i heads among i+l. Delete the large
donors in the order of their heads exactly as in First, Lemma 2.
The positions still belong to ages 3,…,5, each has a private
large-grid cell, and each deleted age a costs at most
(2^(a+1)−1)/26. In the short-gap table maximize over actual
completion profiles after deletion. In the other table maximize
over permitted final gaps at least the lower bound obtained by
subtracting the deleted lengths from the remnant gap. For zero
deletions keep the exact gap. In both tables use (2) at the
**final** profile, rejecting g = 0 with m < 8. These maxima
do not require that (2) survive deletion. The total price for z
is the maximum over the number of remaining heads after summing
the entries for that number, with the same capped tail comparison
as `EarlySieve.levels`. Its successive ratios are unchanged.
The routine `price` chooses k′ by stopping when the next trial
factor including the surcharge reaches one. Only legality of the
choice is required. Each near coefficient is rounded upwards on
the 2^−224 grid.

## 6. From first prices to (1)

Apply [Interior §§2 and 4–6](Uniform2754WorkerThreeInterior.md)
and the grouped implementation in
[InteriorFold §§1–5](Uniform2754WorkerThreeInteriorFold.md).
To specify precisely what is imported, take the following paper
inputs from those arguments.

* The spill bound, independent rank words by block with a shared
  target word, and the terminal guard convolution of
  [Sites](Uniform2754WorkerThreeEarlySites.md) apply to the same
  physical tickets. None depends on the first trail.
* Record the actual centers, arrivals and unresolved masks.
  Keep j unresolved. Use D or O before j and the D, O or X
  alternatives after j, subject to the near rule. Use the later
  positive polynomials and their outgoing selection bounds from
  [First §§5–7](Uniform2754WorkerThreeEarlyFirst.md). Fixing the
  monomials before applying (2) is valid since every such choice
  on an actual draw has the stated coverage. Keep the necessary
  label incompatibilities, then drop absence tests. The sum is
  over positive prescriptions under the original ticket law.
* Use the matching expansion in increasing root order. First
  contacts can pass labels forward at distances 10 through 20.
  All such head prices are included before computing the fees
  of later slots. Earlier roots have their ordinary transfer,
  with no dependence on the new first price. A later root t has
  its last request by t+9, so it still reads only earlier roots.
  The extra distance 20 applies only to the first root. No
  ordinary transfer row needs extending. Through age nine,
  the physical exclusions for first sites are proved in §§3–5.
  The within-block move for post-j resolution requests in
  Interior §4 preserves each label's order. If a moved request
  crosses a newly retained first marker on j+10, §3 already
  excludes equality of the two labels, including at equal dates.
* On each near age z use coefficients 2^−f for a free slot
  f = 1,…,z+1 and 2^(−z−2) each for the prescribed arrival and
  immediate exit. These sum to one and concern original turn
  bits, independent of rank words. The upper-boundary omission
  is uniform over those turns. No new near age has been added.
  The ordinary charge includes the no-endpoint case and the
  immediate exits.

These substitutions supply precisely a nonnegative first vector
and nonnegative forward prices to the grouped recurrence. For each
width and each class sum over j = 1,…,27 and the exit limits
1,2,3,6,12 strictly below q followed by q. Use current-limit prices
throughout each calculation. A path contributes to the marked
component exactly at the first limit covering all its exits.
The component at the guard is zero. If the suffix pair is (v,a),
a transition of weight w contributes (wv,wv) on a mark and
(wv,wa) otherwise. Count compression, the large-count majorant,
separate maxima of the first coefficients and upward rounding
are the same as in InteriorFold. The input has binomial weights
and initial flag zero. Thus for the numerator X returned by
`subtotal`, the corresponding non-spill probability is at most

    X / (u^q · 2^200).

Sum the separately rounded products of these quantities with W,
then add the rounded product of W with the spill allowance once
per width. This also works at load four where strictShape and
capacity leave no admissible trail. Summing the three width
bounds gives the Bound column below. Comparing with the literal
ceilings proves (1) subject to the cited paper inputs.

## 7. Replay

Run from the repository root using Python 3.11 or later. The first
command checks one load, the second checks all loads. No archived
tables from the residual forecast or generated inputs are needed.

```sh
python3 -IB docs/reduction/scripts/CompleteBand2752.py 22
python3 -IB docs/reduction/scripts/CompleteBand2752.py
```

The [replay manifest](replay.toml) uses the single-load example.
To compare the bound, ceiling and slack with row 22 below, run

    python3 -IB tools/replay_notes.py CompleteBand2752

The [replay](scripts/CompleteBand2752.py) checks the boundary words
and incident counts, reads the 25 ceilings, checks their sum against
376.549258 µG, and evaluates the supplied loads. Each width line gives
q, u, ticks for b = 4,…,7, ticks for b ≥ 8, spill ticks and their sum. Each load
line gives q, the resulting bound, the ceiling and the slack.
The head count and tail calculations reuse
[EarlySieve](scripts/Uniform2754WorkerThreeEarlySieve.py).
[InteriorPrices](scripts/Uniform2754WorkerThreeInteriorPrices.py)
accepts the class-specific allowances and the exclusive upper
offset of the first front.
[InteriorFold](scripts/Uniform2754WorkerThreeInteriorFold.py)
takes the class-specific mixture before maximizing across the
compressed fiber. The cache key includes the mixture function.

The calculation gives 289,527,734 ticks, under 276.115164 µG.
The sum of the ceilings exceeds this by 105,312,780 ticks.
The comparison is separate at each q. No slack is moved between loads.

| q | b = 4–7 | b ≥ 8 | Spill | Bound | Ceiling | Slack |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 0 | 949 | 949 |
| 5 | 66 | 0 | 0 | 66 | 1831 | 1765 |
| 6 | 492 | 0 | 0 | 492 | 3125 | 2633 |
| 7 | 2691 | 0 | 0 | 2691 | 6035 | 3344 |
| 8 | 11533 | 0 | 0 | 11533 | 17541 | 6008 |
| 9 | 39921 | 4853 | 0 | 44774 | 64111 | 19337 |
| 10 | 115890 | 19511 | 0 | 135401 | 219374 | 83973 |
| 11 | 288496 | 58071 | 0 | 346567 | 633145 | 286578 |
| 12 | 622092 | 175321 | 0 | 797413 | 1556586 | 759173 |
| 13 | 1195086 | 478455 | 118 | 1673659 | 3298739 | 1625080 |
| 14 | 2053600 | 1193914 | 1201 | 3248715 | 6167140 | 2918425 |
| 15 | 3171556 | 2751543 | 6215 | 5929314 | 10353414 | 4424100 |
| 16 | 4671740 | 4928841 | 21503 | 9622084 | 15734168 | 6112084 |
| 17 | 6119557 | 8680862 | 55930 | 14856349 | 21659335 | 6802986 |
| 18 | 7411507 | 9472024 | 116662 | 17000193 | 27371260 | 10371067 |
| 19 | 8433316 | 13439995 | 203265 | 22076576 | 32314299 | 10237723 |
| 20 | 8985687 | 18437356 | 304291 | 27727334 | 35931592 | 8204258 |
| 21 | 9059830 | 23900329 | 399547 | 33359706 | 37816142 | 4456436 |
| 22 | 6316424 | 29754482 | 467447 | 36538353 | 37935237 | 1396884 |
| 23 | 5895027 | 21211843 | 493368 | 27600238 | 36432768 | 8832530 |
| 24 | 4756687 | 18570069 | 474502 | 23801258 | 33803809 | 10002551 |
| 25 | 3777646 | 16857586 | 419295 | 21054527 | 29835493 | 8780966 |
| 26 | 2764671 | 13839279 | 342789 | 16946739 | 25552472 | 8605733 |
| 27 | 2075579 | 12691975 | 260801 | 15028355 | 21139815 | 6111460 |
| 28 | 1380739 | 10159064 | 185594 | 11725397 | 16992134 | 5266737 |
| Total | 79149833 | 206625373 | 3752528 | 289527734 | 394840514 | 105312780 |
