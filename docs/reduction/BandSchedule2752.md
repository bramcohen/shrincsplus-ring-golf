# A positive schedule on the selected bands

Paper proof of the schedule construction and the pos and dom premises of
[Bands.joint_of_kernel](../../src/Uniform2752InteriorBandAssembly.lean)
at `b74acc6983`. Use the original [selected plan](../../src/Uniform2752InteriorBandPlan.lean)
with the original 208 sieve evaluations. Here is the statement for
the physical path construction. Write P for a family of
[PathsAt](../../src/Uniform2752InteriorBandSchedule.lean) and I for the
type of descriptions, with both depending on width index and load.

    I : Fin 3 → ℕ → Type
    P : ∀ k q, PathsAt (I k q) k q

    cover : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ x ∈ (P k (i.val+1)).paths, (P k (i.val+1)).mass x a r

    sched k q := (P k q).sched selected

The conclusions pos and dom are then exactly the two schedule
arguments of joint_of_kernel. The last two inputs, Sound and
Certified, concern upper bounds. The construction below fixes which
masses they price. It uses the physical cover lemmas in
[First](Uniform2754WorkerThreeEarlyFirst.md),
[Sites](Uniform2754WorkerThreeEarlySites.md) and
[Interior](Uniform2754WorkerThreeInterior.md) as paper inputs.

## 1. Define the terms before taking expectations

Fix k, u = 16·2^k and q = 4,…,28. For a bucket a of q labelled
helpers and a target r let E mean interiorD k q a r and Helpers.A
k q a r. By [interiorD](../../src/Uniform2752InteriorFoldSum.lean)
and [deepAt](../../src/Alias29ContactsPartition.lean) choose the first
date j in 1,…,27 on E. It is unique. Two dates would make
[Direct or Immediate](../../src/Alias29ContactsRepair.lean) at the
earlier one both false and true. The same draw has regularity at all
44 turns and the final guard by [Event.regular](../../src/Alias29ExternalEvent.lean).

Use exact center runs from the draw. A center at t occupies the target
site wₜ. It resolves t by divergence or by following with rank digit
at least the target's. A run starts at zero or on entry to the center
from a different site. The two possible parents are the center and
Aₜ = wₜ + 1024 + bₜ, where bₜ is the target bit, with addition modulo
2049. The latter takes the opposite bit. This follows by solving
2x+b = w_(t+1) for each b. A diverging run exits one unit from the
target on the following date. A run cut by a four-turn boundary is
continued from that boundary when it has survived.

A helper has at most one such run in a block. After divergence the
signed displacement is ±1. Its next update has form 2d+δ with
|δ| ≤ 1. Until the block ends the sign persists and the absolute
value is at most 15 by induction, so reduction modulo 2049 cannot
give zero. This includes divergence on the first turn. Thus the
[helper sets](../../src/Uniform2752InteriorFoldHelpers.lean) count
labels with the required multiplicities. On E the count at entry
is at most q, at four at most 18 and at each of 8,12,…,44 at most
12. At most 14 labels arrive per block, including any compulsory
arrival. At the first nine blocks the exit counts d_b satisfy
d_b ≤ q. Keep the actual unresolved mask even if a slot is freed.

An index x is a finite description of the following choices.

* Record j, the initial center set, the runs, their arrivals and
  exits, and the unresolved masks. Record the branch t and the
  first-marker representation of §2, including its near case and
  ordered small-site selection.
* Record the monomial chosen at each required ordinary slot in §3,
  and a witnessing label per distinct requested site. Keep the
  distinct ordered extra arrivals per date and the ordered distinct
  noncenter guard labels of §3. Keep the actual Guard test through
  that selection. Record the compulsory arrival separately.
* Keep distinct alternatives of each sum distinct in the index,
  even for equal numerical coefficients. Include the coefficient
  choices when they vary with the local data. They range over a
  finite set since all choices come from finite tables and draws.

Use as paths the finite union of these descriptions over E draws.
For example one can first enumerate the supported alternatives
including orders and labels on each draw, then take the image into
the description type, dropping the draw itself. A fixed description
on one draw occurs once. Any expansion with repeated identical
summands can retain a summand index to achieve this. All dimensions
are finite since the dates, labels, sites, masks and ticket types
are finite. Outside the load range take an empty path set and zero
masses.

Define mₓ(a,r) to be zero unless E and the description is realized
on this draw with the recorded tests. Otherwise take the product of
the first and ordinary monomial coefficients times

    (∏_s 1/m_s!) · 1/h!,

where m_s counts extra arrivals at date s and h counts the chosen
noncenter guard witnesses. The mass uses no factor for the probability
of the draw. In particular target turns, rank words, near-case
probabilities and owner multiplicities enter when averaging. They
are not precharged in mₓ. The sum may exceed one. Every factor is
nonnegative, proving P.pos and hence pos by PathsAt.nonneg.

## 2. First date and the branch

At j the center cannot resolve. Divergence would visit the sibling,
and a sufficient rank while following would give GoodSend. Either
would give Direct. Thus regularity gives Joined at that sibling.
Take an inclusion-minimal subset of occupied first markers of ages
0,…,5 preserving their union at depth nine, as in
[Interior §3](Uniform2754WorkerThreeInterior.md#3-first-witnesses-and-the-date-limits).
Both age-zero endpoints would imply Immediate. The three complete
triples form the true branch. All remaining choices, including
incomplete covers, form the false branch. Retain all permitted
representations in the sum. At least one occurs. The first supported
date is 7−k and complete triples have a marker by j+2, so their
j is at least 5−k. These are exactly the lower limits of
[dates](../../src/Uniform2752InteriorBands.lean).

Here is the pointwise first-site calculation needed even when the
cover is incomplete. For m retained large markers let λ be the
lower bound on occupied small-site weight from Interior §3 after the
endpoint deduction. Its inputs are the gap image count, known-site
bounds through date 43 and the endpoint exclusions. The remaining
site weights w count covered gap cells, each at most eight.
[Injectivity](../../src/Alias29ContactsMarkDistinct.lean) gives
distinct helper labels at these markers through age eight. Use the
same legal length l as the first-site pricing calculation, with
l ≤ q−m and l = 0 or λ > 8(l−1). At prefix length d < l the remaining
occupied weight is at least λ−8d. For each extension by a fresh site
give the factor w/(λ−8d). Summing extensions gives at least one.
Backward induction over d proves total coefficient at least one,
including the empty selection. A triple uses l = 0. The proof works
for every legal length. If selected using the band or incoming flag,
fix those from the recorded runs and masks before this extension.
No averaging conditioned on the outcome is needed.

At an absent near endpoint use the ordinary schedule. At age z ≥ 0
use [the sharing rule](Uniform2754WorkerThreeEarlyFirst.md#collisions-with-the-later-schedule)
for the actual oriented bits. The first one in positions 1,…,z+1
frees precisely the corresponding request. With all zeroes the
endpoint is A at j+z+1. Its labelled bit determines compulsory
arrival or immediate exit. In the former case remove this label
from the list of extra arrivals at this date. The endpoint then
supplies that run once. In particular no probability of the free
case is needed to obtain pointwise coverage.

## 3. Remaining slots and guard

For each unresolved turn t other than j or the free turn use the
following ordinary cover. In the coordinates of Sites §2, Dₜ is
the other parent of the sibling, and O_(t+1) the other parent of
its outward child. Write D and O also for their occupancy indicators.

* Before j take D+O. A sibling visit or GoodSend requires D or a
  resolving center. In their absence Immediate requires both children
  to have occupied parents. For the outward child only O remains.
  First therefore implies D+O ≥ 1.
* After j use D+O plus the outer-child cover. When both sites are
  absent, [Sites Claim 1](Uniform2754WorkerThreeEarlySites.md)
  gives a Joined, unvisited outward child. For t ≤ 35 use
  [the positive polynomial](Uniform2754WorkerThreeEarlyFirst.md#positive-polynomial).
  Thin to maximal occupied intervals, preserving the union. Take
  available large intervals up to the sufficiency or length stop.
  At a stop the term has coefficient one. Otherwise the remaining
  small weight is at least the required positive remainder. Raising
  their ratio to the prescribed power thus gives at least one.
  Expanding and reducing repeated indicators leaves the value
  unchanged. Capping a used coefficient above one already supplies
  one, and rounding other coefficients up preserves domination.
  Restoring the other occupied sites can only increase this sum.
  For t = 36,…,42 use the complete-cover expansion of Sites §2,
  identifying the shared boundary site. At 43 use its single
  retained endpoint. These are the indicated
  [last roots](Uniform2754WorkerThreeEarlyFirst.md#last-roots).
* A resolved slot and a freed request have the unit term. Retaining
  the actual mask prevents a free unresolved slot from being
  misclassified as resolved in later flag updates.

### Select the guard witnesses on the draw

Keep the actual [Guard](../../src/Alias29ContactsGuard.lean) indicator
until this step. Fix the target and all helper columns. Give each
label the four bits of
[Sites §5](Uniform2754WorkerThreeEarlySites.md#5-final-column-and-ordinary-words),

    S, T, (R ∨ X false), (R ∨ X true).

Guard holds exactly when their union is 15. Indeed an R witness
supplies both last bits. Without one the two X witnesses are
necessary and sufficient, and may be different labels.

First OR **all** center masks at date 44 into C. On a Guard draw
choose one subset H of noncenter labels of least cardinality for
which C together with the masks of H covers all four bits. Break
ties by a fixed order on subsets of the labelled bucket. Such a set
exists since all noncenters suffice. Take H empty if C = 15.
Off Guard assign no witness term. This test and choice precede
any deletion of the negative information in the prescription.
There is no extra factor for the number of possible minimal covers.

For each a in H, deleting a leaves a bit uncovered by minimality.
That bit belongs to a and is missing from C and every other label
of H. Such private bits are distinct. Thus h = |H| ≤ 4 and in every
permutation each of the h successive OR steps strictly increases the
mask. This holds also for the last step, with final mask 15. Each
chosen label affects the target, hence has a common two-step
descendant. The congruence 4d+i ≡ j′ mod 2049 with i,j′ in 0,…,3
gives the nonzero offsets ±512, ±513, ±1024.

Retain all h! orderings of **that one set**, each with coefficient
1/h!, even for equal offsets. Labels are distinct. The ordered sum
is exactly the Guard indicator, including the empty ordering. A
single label supplying several bits is counted just once. This
choice permits both the trivial guard bound one and the following
column-count upper bounds on the same event.

For the latter, after selecting H one can discard the tie-break
and global minimum-size test, keeping the private-bit test on the
ordered list relative to C. Alternatively retain just strict growth.
At fixed target column use the ordinary c center steps of Sites §5.
For each of the h noncenter steps replace its update by

    v′[z] = Σ_{i OR j = z, z ≠ i} v[i] O[j].

This counts precisely the strictly growing ordered prefixes by
induction. Read coordinate 15 after h steps. For the private-bit
version instead retain the center mask and list of at most four
noncenter masks and test deletion of each list member at the end.
Every selected ordering passes both tests. Private bits imply
strict growth, while strict growth in one order alone need not
imply private bits. The column denominator 1020^(1+c+h), factor
1/h! and position charge (g/2048)^h stay as in Sites §5.
The column sum uses the original product law with the indicated
tests inside the sum. It never treats the selected labels as
independent conditional on selection.

For any supported first representation and near case, multiplying
the required ordinary cover sums and the guard sum gives at least
one. Select the actual labels witnessing each occupied site.
Coincident occurrences inside a product use one label per distinct
site. Use the separation and compatibility rules in
[First Lemma 4](Uniform2754WorkerThreeEarlyFirst.md#6-schedule-domination-and-elimination)
for the simultaneous choices. For a fixed set of m extra arrivals at
one date, all m! permutations of its distinct labels occur. Their
weights sum to one, also when m = 0. The same applies to a fixed set
of h guard labels. This proves the lower bound after inserting both
ordering denominators. Summing over §2 gives cover by distributivity
and nonnegativity. This step concerns one draw. No product of
single-site marginal probabilities occurs.

## 4. Domination and the handoff to Sound

Give x the [PathKey](../../src/Uniform2752InteriorBandPartition.lean)

    (t, j, max_{0≤b<9} (d_b − 2·[k=0 and b=0])₊).

The order here is branch, date, adjusted exits. A **case** is ordered
branch, cap, date. By adjusted_bound and §1 the last key component
is at most q. The date bound of §2 proves the remaining valid field
whenever mₓ is nonzero. Define P using these keys, paths, mₓ, pos and
valid. For every such term PathKey.unique assigns exactly one case
in cases selected k q. Equivalently inBand_iff_blocks requires the
first nine exits to meet the high bounds, with some violation of the
previous endpoint when it is positive. Add two to both endpoints
only in block zero at width 16. With predecessor zero no violation is
needed, so the no-exit term belongs to the first band.

Apply PathsAt.dom to cover with q > 0. Its schedule_sum identity
sums each nonzero term once, giving

    1 ≤ Σ_{c in cases selected k q} sched k q c a r

on E. There is no extra test of the last two blocks. The excluded
count event is paid once by the spill bound in the route theorem.
This proves dom. In particular it is unnecessary to choose a single
case per draw or to prove that two first-site representations of one
draw have equal exit prices.

For [sound_of_programs](../../src/Uniform2752InteriorBandProgramSound.lean)
the cost test is on the unconditioned double average of mₓ over a,r.
Dropping the E restriction and negative visit tests enlarges a
nonnegative term. At fixed band c any grouping by assignments must
retain the trace used for payment. One may replace a set of indices
with the same key by one index whose mass is their sum. This preserves
sched pointwise. If also grouped under a single trace, the aggregated
price must pay the entire group. The required BandProof.pay is the
sum of prices over **all** its members with that trace times
u^q · 2^200, bounded by one Program.charge. No additional copy of
the initial multiplicity or near-case probability enters pos or dom.

The proof inputs for formalization are the physical first and ordinary
cover lemmas, simultaneous label compatibility and identification of
these descriptions with the ones used for the program prices. The
finite partition argument alone gives no price bound.

## 5. Budget at the interface

With Sound and Certified for the same P and kernel, joint_of_kernel
gives 2530580843 ticks, hence J ≤ 2413.35. With L ≤ 1144 one can take
F ≤ 1154.15 directly in [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean).
Alternatively keep F ≤ 1064.02, J ≤ 2503.3. Multiplying both numerator
and ticks by 1037/1000 in [joint_of_route](../../src/Uniform2752InteriorBandRoute.lean)
still fits since spill is nonnegative and
1037·2530580843 < 1000·2503.3·2^20. This changes the upper bound step
after Sound, leaving sched, pos and dom identical. These are alternative
uses of the margin, as detailed in [BandBalance2752](BandBalance2752.md).
