# A partial probe on the selected symbolic menu

Use ReaderMenuChoice2752, ReaderMenuGrid2752 and ReaderPartialProbe2752
at bramcohen/astra-w23-menu fea73fa26, and the namespace and opens of
ReaderMenuChoice2752. This proves the accounting step of §4.4.4
conditional on the physical label law and hidden-prefix replay.
The construction works even if physical slots include unselected
or unused positions.

## 1. One charged step

Take the actual grid point including both key indices. At a fixed
step i < N on a usable row inspect the very Run in ReaderGrid2752.HitMid.
Keep the actual gate M,hid. Define a request u as follows. If the
snapshot is an ask q k with history es, cached q es = none and
M.decode q = some r, take es,r. Set active to

    ∃ j v, selected M hid es r = some (j,v) ∧ hid es j.

Otherwise use active false and arbitrary history and ring, for example
[] and the seven-zero ring. The activity test is before testing the
guessed operand for equality. It is important to include the hidden
test for unary because selected only maps selU in that case.
Define mᵢ as ind HitMid and zᵢ as ind (kind i = some .middle) using
ReaderLiveCounts2752 §1, extending both by zero on unusable points.

~~~lean
theorem middle_selected {sz : Sizes} {V : Type} (u : Request sz V)
    (hit : u.M.Hit u.hid u.es u.ring) :
    ∃ j, selected u.M u.hid u.es u.ring = some (j,u.M.val j) ∧ u.hid u.es j
~~~

Split on M.kind as in selected_hit. At unary take the witnessed
index and retain the second conjunct of the hit. At half left use
the false side and its Elig.1, rewriting the selected conditional
by that same Elig. At half right use the true side and its Elig.1,
rewriting both tests by the failure on the left and success on the
right. At none eliminate False. In particular every witness of
HitMid identifies the unique current q, history and ring by
injectivity of the snapshot and some. It gives u.active and u.M.Hit.
Conversely active plus Hit reconstructs the existential from that
snapshot. The middle charge is exactly activity by the unary and
half tests above, provided the middle domain has the disjointness
of ReaderLiveCounts §1. In fact for the upper bound it suffices
that activity implies the charge. An unencodable operand can still
be charged. It cannot give a hit at an encoded selected value.

## 2. Variable slots versus physical slots

For one projected context c let D index the erased positions.
Take an injection a : D ↪ V into the actual menu, fixed in the
context. Require that every selected hidden input of an active
request is in its range. This is weaker than requiring every
slot of V to be selected. Use the following projection.

~~~lean
def asks {sz : Sizes} {D V : Type} (a : D ↪ V)
    (u : Request sz V) (p : D × Label) : Prop :=
  u.active ∧ selected u.M u.hid u.es u.ring = some (a p.1, encode p.2) ∧
    u.hid u.es (a p.1)

theorem asks_unique {sz : Sizes} {D V : Type} {a : D ↪ V}
    {u : Request sz V} {p q : D × Label} (hp : asks a u p) (hq : asks a u q) :
    p = q
~~~

Apply Option.some.inj to the composite of the reversed first
selection with the second. Apply Prod.mk.inj, then a.injective
and encode_eq. Set r c x to some p for the unique witness of
asks at u(c,x), otherwise none. This construction needs no
inhabitant of D. For each j in D assume u.M.val (a j) = encode (x j).
Then mᵢ = 1 implies wins (r c) x by middle_selected, the range
hypothesis and this equation. A nonempty probe gives activity,
so zᵢ = 1. These are exactly the two pointwise comparisons needed
below.

For the slot calculation in PhysicalMenu2752 use as j the tuple
(owner, site within owner, degree) on selected keys. The four
quarter sites each contribute 8 positions. The two half sites
each contribute 7 positions, omitting degree zero. Thus there are
46 per active owner. At quarter site 2a+b with selected index v
use the slot 5(2a+b)+v with 0 ≤ v < 5. At half site a with selected
index h use 20+25a+h with 0 ≤ h < 25. Keep place, owner and degree
in the physical index. The intervals [0,5), [5,10), [10,15),
[15,20), [20,45), [45,70) are disjoint. They recover the site,
then the within-site index by subtraction. This proves injectivity
for this layout. Build the variable part of val by storing encode
of the projected label at this position, using the same selected
links as the record. Thus val holds by evaluation. The physical
hypothesis is that the menu routes all hidden selections to these
positions and evaluates its records using this layout. If V already
indexes just the symbolic positions take a the identity.

## 3. Transport and counting

Suppose at a selected hidden physical input a j the replay across
two box points differing at most at j gives Request.Same. Then
StableAt follows directly. Indeed asks implies u.probe =
some (a j,guess) by probe_iff. Apply Request.transport and then
probe_iff in reverse to recover asks at the second point. Uniqueness
there gives the same projected probe. It suffices to have this
comparison for the actual selected index. The comparison need not
transport the previous hits or the current equality test.

Use the destination lift of ReaderPoolLaw2752 §6. The requests can
come from different supported lifts at different x. For the above
comparison it is sufficient that all lifts supported at x have
the same projected probe and that the projected probe satisfies
the adjacent-label comparison. Alternatively include the lift
randomness affecting the probe in c and check the comparison at
fixed randomness. Equality just in distribution at each x does
not justify arbitrary independent choices of lifts for replay.

Use the marginal identity twice, for mᵢ and zᵢ. Multiply the two
pointwise comparisons by the nonnegative product weight, sum on
the box, rewrite the indicators as filters, and sum with the
nonnegative scales. This gives cover and charge of partial_eM
without a common physical menu type across contexts. The exclusion
bounds are 4 and 24 by the slot counts and omission of the selected
entry. Invoke partial_eM, sum over i and exchange finite sums.
ReaderLiveFees2752.kindCount makes the sum of zᵢ exactly liveZ,
and M is the sum of mᵢ. The existential indicator is bounded by
that sum even at N = 0. This proves eM with readerGamma, leaving
the larger readerGamma' to budget.

### Inactive points

In partial_eM put each unusable point in its own class with D
empty and r constantly none. The single empty assignment has
weight one and scale one. Both contributions are zero. The same
construction works at a usable point known to have no possible
hidden selection, since mᵢ is then zero.

For request_eM the empty type proposed in the original §6 would
be wrong. MData.sel applied to the all-zero ring and false would
give an inhabitant of Empty. Instead take D = Unit, E empty,
destination constant, inactive request on every x, kind constantly
none, candidates empty, val j = encode (x j), excluded sets empty,
selU constantly none, sel constantly (), hidden false. The probe
is constantly none. Total weight is one by Probe.total, so the
dummy box preserves every destination test with scale one.
Neither dummy construction changes the real service.
