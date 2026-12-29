# Pointwise coverage and simultaneous labels at 2,752

At `7152fc5b89` take exactly the descriptions and masses P from
[BandSchedule](BandSchedule2752.md), including selection of one guard
set before any relaxation. For k in Fin 3, q = 4,…,28, a bucket a and
target r put E = [interiorD](../../src/Uniform2752InteriorFoldSum.lean)
k q a r ∧ [Helpers.A](../../src/Uniform2752InteriorFoldHelpers.lean)
k q a r. The two claims on E are as follows.

1. Every tuple of supported first and ordinary monomials with the
   actual runs, masks and near case admits simultaneous witness labels
   in every order of the extra arrivals within each date and of the
   chosen guard set. The assignment obeys the distinctions, record
   order and four exclusions of [Interior §4](Uniform2754WorkerThreeInterior.md#4-which-labels-can-be-subtracted).
2. For every legal choice of small-site length as in BandSchedule §2,

       1 ≤ ∑ x ∈ (P k q).paths, (P k q).mass x a r.

   This supplies cover in [PathsAt.dom](../../src/Uniform2752InteriorBandSchedule.lean).
   The claims precede averaging. Identification of the program prices
   and the upper bounds Sound and Certified are separate.

## From tickets to occupied sites

By [deepAt](../../src/Alias29ContactsPartition.lean) we have
[regular](../../src/Alias29ExternalEvent.lean) and
[First](../../src/Alias29ContactsRepair.lean) at a unique j in 1,…,27.
Uniqueness uses the earlier date in the last conjunct of the later
First. The tapes take positions and directions from Event.path and
Event.turn, with digits from Event.digits. Helpers.site is the value
of exactly this position. In particular equal tickets at different
bucket indices have different labels. The site update is
[2x+b modulo 2049](../../src/Alias29Population.lean). Write w and b
for target sites and bits. The two parents of its next site are wₜ
and Aₜ = wₜ+1024+bₜ. Entry from A requires bit 1−bₜ, exactly
ArrivesAt. Use the actual runs and resolutions of BandSchedule §1.
After a divergence the displacement starts at ±1. Each subsequent
step doubles it and adds −1, 0 or 1. Through the block it stays
nonzero with magnitude at most 15. Thus a label enters at most once
in that block and an entering center cannot also be an arrival.
Helpers.A bounds the actual center counts by q, 18, then 12 at the
successive four-turn boundaries and all arrivals by 14 per block.

The sibling has parents wₜ and Dₜ = wₜ+1024+1−bₜ. A resolving
center gives Direct. Conversely without such a center or D, neither
a visit to the sibling nor GoodSend is possible. Valid now gives
Joined at the sibling. Its outward child at t+2 is
y = 4wₜ+3(1−bₜ). Its parents are the sibling and
O = w_(t+1)+1024+(2 if bₜ=0 else −1). Without O both are
unvisited, so Immediate fails and y is unvisited and unsent from
its parents. Unfolding Joined gives Joined at y of height 44−t.
Hence at unresolved t < j the occupied D or O alternatives sum to
at least one. At t > j without either we have exactly the live root
of [Sites §2](Uniform2754WorkerThreeEarlySites.md#2-positive-charges-and-known-sites).
At j itself First excludes resolution and both age-zero markers
together, which would supply a parent for each child as required by Immediate.

## Local cover sums

Use the known-site bounds K of [Interior §3](Uniform2754WorkerThreeInterior.md#3-first-witnesses-and-the-date-limits),
including its extension of the [wave check](scripts/Uniform2754WorkerThreeEarlyWave.py)
to q = 4,…,28 with cap28 and actual q in each scan. In particular
K₄₆ = q. Use the longer first-date range through **27** in that
section. No lower bound of 29 on the load is used below.

**First sibling.** Use [firstCone](../../src/Alias29ContactsDeepSplit.lean)
at depth nine, legal since 45−j ≥ 18. In the frame of the sibling
orient the target bit to one. At age i a marker at x has
0 ≤ x ≤ 2^i and occupies 1024+x relative to the frame. At depth n>i
its [covered interval](../../src/Alias29ContactsUncovered.lean) is

    [(2x−1)·2^(n−i−1), (2x+1)·2^(n−i−1)) ∩ [0,2^n).

Thin the occupied ages 0 through 5 to a minimal subset preserving
their union. Write m for its size, G for the uncovered cells and
η for the number of absent ends. Intervals at one end nest, so
at most one survives per end. The complete triples are exactly
the central age-one interval with endpoint ages (0,1), (1,0) or
(1,1). Indeed the two ends alone cannot meet. With at most one
age-zero end the middle interval must span at least 128 cells,
and at age two the length-128 interior intervals have centers
128, 256 or 384. None spans the necessary gap from 128 to 256
or 256 to 384. The age-one interval forces both ends to have
age at most one. This also proves the triple date test because
the first possible contact is 7−k, as shown below.

Let X be the cells of G covered by occupied ages 6 through 8.
Each remaining cell gives a Joined site at j+10. For h = 2,…,6
count all residues 2^h x+t for x in G and 0 ≤ t < 2^h, up to a
common translation and possible reflection. Call their count Mₕ.
From G outside X each path of h steps stays Joined or uses a Sent
step. At step l there are at most q sent outputs, one opposite turn
per label, with at most 2^(h−l) final sites each. Thus

    Mₕ ≤ 2^h |X| + max_(0≤i≤27) K_(i+10+h) + q(2^h−1).

The latest date is 43. At h=2 we have M₂=4|G| by injectivity.
This proves both the full and the weaker gap bounds of Interior §3.
Deleting all small endpoints loses at most four cells per absent
end by nesting. Each remaining marker has weight equal to the
number of its cells in G, at most eight. Their occupied weight sum
is at least the resulting λ. By [oneMark](../../src/Alias29ContactsMarkDistinct.lean)
distinct first markers through age eight have distinct labels.
Thus m ≤ q and λ ≤ 8(q−m). After d distinct small choices at
least λ−8d weight remains. Dividing each next weight by this
positive denominator for d below the chosen legal length gives
extension sum at least one. Induct backwards, starting with one
at full length. Length zero includes the triple and empty cases.
The argument applies to a length fixed using the actual exits and
incoming flags of each branch before the extensions.

**Ordinary roots.** At a live y for t ≤ 35 use the forward frame
and [frontier](../../src/Alias29ContactsFrontier.lean) at depth eight.
The N unblocked cells give distinct known sites at s=t+10 since
256 consecutive residues are distinct. Applying
[localStep](../../src/Alias29WaveLocal.lean) i times to that window
gives 2^i N ≤ K_(s+i)+q(2^i−1) for 0 ≤ i ≤ min(3,46−s).
The last width before a step is at most 1024. Taking the minimum
after flooring, also with 256, gives the window in Sites §2.
Subtract this from 256 and deduct two at t=35 for the two omitted
age-seven endpoints of length one. The retained union therefore
has at least the required coverage.

Apply [First Lemma 3a](Uniform2754WorkerThreeEarlyFirst.md#positive-polynomial)
on a maximal-interval thinning of this union. Take occupied weights
128 then 64 until sufficient, four sites selected or exhaustion.
The first two stops give a unit term. Otherwise the remaining small
weights sum to at least the outstanding requirement. Their normalized
sum to any prescribed nonnegative integer power is at least one.
Grouping the expansion by distinct sites preserves its value on
indicators. If any used coefficient is capped at one it alone suffices,
and upward rounding preserves the inequality. All retained terms
are antichains and remain supported on restoring the other sites.

For t = 36,…,43 use completeCover at height 44−t. In the complete
recursion of [Sites](Uniform2754WorkerThreeEarlySites.md#complete-roots-t--3643)
each node half is covered by its boundary marker or by deeper markers
in that half. This follows from the interval formula since the half
boundary is on every deeper grid, and a marker centered strictly
outside cannot reach across it. Induction gives a unit contribution
on full cover, with a shared boundary indicator squared reduced to
itself. Height one requires both endpoints, so keeping just the far
endpoint x=1−b₄₃ suffices. Resolved and free slots contribute one.

## Compatibility on a single draw

Choose a witnessing bucket index at each requested occupied site,
for instance the least one, once per distinct site of a monomial.
Use this same index to determine the near case when the site is A.
Keep the actual arrival lists and guard set. We verify that these
choices work together, including when labels recur across dates.

**Same date.** Use the nine preceding target bits as a binary integer
u, padding with leading zeroes on a shorter prefix. Subtract the
advanced starting position and then 1024. The contacts A,D have
coordinates u,u+1 in some order. O has u+2 for even u and u−1
otherwise. An ordinary marker from t at s=t+n with 2 ≤ n ≤ 9
has coordinates

    4L floor(u/(4L)) + 3L(1−bₜ) + [0,L],    L = 2^(n−2).

This follows by advancing y by n−2 zero turns before adding the
marker displacement. For n=2 the four residues of u modulo four
separate this interval from A,D,O. For larger n it occupies the
outer quarter opposite the target half, while the younger intervals
and A,D,O are contained in the closed target half. The same
calculation holds with only the available prefix. First markers
at age i use the interval obtained by flipping bit i of u (counting
from the low end), clearing its lower i bits and adding [0,2^i].
Reflection reverses the order of this interval. All these positions
before subtraction of 1024 lie in [1024,1536] in the advanced frame.
On the initial prefix they lie in 2^s w₀+1024+[0,2^s]. While
16·2^k·2^s ≤ 1024 this is inside [1024,2048] and every helper is
below 1024. Hence first support is no earlier than 7−k.

At a first marker date j+1+i, only requests from slots after j
can meet it, since earlier slots use at most the following date.
In the oriented frame from j the first interval is [0,2^i] and
later contacts lie in [2^i,2^(i+1)] after subtracting 1024. Only
the near endpoint can coincide. At most one is retained since
the large endpoints nest and the small endpoints were dropped.
Apply [First Lemma 1a](Uniform2754WorkerThreeEarlyFirst.md#collisions-with-the-later-schedule)
with that age z. The first one at position f among the following
z+1 oriented turns singles out X from j+f if f<z, O from that slot
if f=z, or D there if f=z+1. Omitting that slot's ordinary request
removes the overlap. If all these bits are zero the endpoint is A. If its
chosen label arrives, record it as compulsory, delete it from
the extra list and keep its actual run. Otherwise record its
immediate exit. Either way, all extra arrivals there have different
labels from this one. All ties are now separated except the
deliberately distinct lists. The actual unresolved mask stays
unchanged even at a free slot.

**Terminal columns.** The [guard](../../src/Alias29ContactsGuard.lean)
uses directions 44 and 45. At 44 the tested helpers are centers
and the selected noncenters at offsets J = {±512,±513,±1024}
by BandSchedule §3. O is at ±1023. For an X request at 44 write
its offset from w₄₄ as 1024+d. With L as above and v the final
n target bits, d=3L(1−bₜ)+x−v, 0 ≤ x ≤ L. For bₜ=0 this lies
in [L+1,4L] and for bₜ=1 in [1−4L,−L]. For L=128 both endpoints
x=0,128 were omitted. Hence −510 ≤ d ≤ 511 with d neither 0
nor 1. Thus X avoids J, the center and the exits. It avoids O
by the same-date calculation.

At 45 measure instead from 2w₄₄, using a final zero bit in v.
For bₜ=0 the lower bound becomes L+2 and for bₜ=1 the upper
bound stays −L. When L=1 only x=1−b₄₃ remains, giving d=4 or
−2. Thus the offset 1024+d lies in [513,1536] outside
[1023,1027]. Children of positions at offsets J from w₄₄
lie in [1023,1027] or within two of zero modulo 2049. Children
of centers, exits and O lie within four of zero. Consequently
no retained request at 45 consumes a tested helper's turn at
44. This applies to the chosen guard labels. Selection itself
can inspect other columns, so the selection and minimality tests
on unselected labels must be relaxed before factoring a column sum as in BandSchedule §3.

**Order and exclusions.** Start with contacts in date order, breaking
ties by the specified orders. A continuing run fixes its label until
release. The simultaneous-site calculation excludes a request on
that label or at its exit. For lag d through nine after an exit,
in the nine-turn frame at destination the exit starts at a target
prefix in [0,2^(9−d)−1] plus ±1. Advancing gives a position in
[−512,1023], disjoint modulo 2049 from [1024,1536]. Likewise a
source contact in that frame at 1024+x with 0 ≤ x ≤ 2^(9−d),
for d ≥ 1, goes to

    2^d x − 2^(d−1) + [0,2^d−1] ⊆ [−256,767].

This latter calculation requires its source slot to be within the
nine turns. Both estimates work in shorter prefix frames too.

In a block starting at a with c entering and h ending centers,
move just the post-j ordinary contacts of slots in this block
with position date in [a,a+3] behind the other contacts of those
four dates, preserving order within each list. A moved contact
from slot t crosses only ties or later contacts through a+3.
On ties the labels differ by separation. On a later date s′
we have s′−t ≤ 3, so the source falls in the frame just proved
and cannot reach any crossed site, including first markers.
A guard is never crossed. Thus each transposition is of distinct
labels. Per-label orders, including prescribed bits and the last
record before any subsequent use, are unchanged. The end centers
are known after the block's arrival lists and recorded runs.

* At extra arrival number l starting from zero in the block,
  the c entering and l earlier extra labels are distinct and
  unavailable by the displacement argument. This holds in any
  order on the same turn.
* At pre-j D or O exclude the c entering centers of the slot's
  block. Even at a+4 an exit from that block is too recent.
* For first markers use a = 4⌊j/4⌋. Through a+10 all c entering
  centers are excluded since the earliest exit is a+1. Later
  through a+12 exclude those surviving through a+4, at least
  (c−e)₊ for the block exit bound e. Their first possible exit
  is a+5. These survivors also missed every prior first marker.
  Thus at marker number l the l earlier distinct marker labels
  can be excluded in addition, without counting any twice.
* At post-j ordinary requests exclude all h ending centers of
  the slot's block. For position dates a+4 through a+12 the
  earliest subsequent exit is a+5. For earlier dates an ending
  center was either already present or entered via a contact on
  the same or a later date in that block. The separation and
  crossing arguments exclude both possibilities for the witness.

These are the four exclusions of Interior §4. They do not require
all contacts across different dates to have different labels.
In particular a feasible reuse sees the same previous record
after reordering. This proves the compatibility claim.

## Summing descriptions

Fix an actual minimal large representation. Use its branch, actual
band and incoming flag, and legal extension length. Every supported
extension has the stated near rule, since small endpoints are absent.
For each tuple of supported ordinary terms the simultaneous assignment
above exists. Choose the guard set once as in BandSchedule §3,
including the empty set when the centers suffice. Each extra list
of size m and this guard set of size h allow all m! and h! orders
respectively. Their reciprocal weights cancel exactly. Even if two
tickets or offsets coincide the orders of the labels are distinct.
The description retains the summand indices, so different tuples
and orders remain distinct on this draw. The resulting subtotal
is at least the first extension sum times the product of the
ordinary sums, each at least one. Equivalently sum inside out if
the later choices depend on an earlier extension. Every other
description has nonnegative mass. This gives claim 2 and hence
dom by PathsAt.dom with q positive.

The [check](scripts/BandCover2752.py) compares all 25 loads with the
wave windows and first image caps, enumerates the three triples,
reuses the [geometry checks](scripts/Uniform2754WorkerThreeInteriorCheck.py)
including the 1,022 near cases and 15,360 center and exit cases,
and independently advances all 512 terminal words from date 35.
